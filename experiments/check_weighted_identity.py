"""Independent bounded audit of weighted-core algebra, using GF(16).

This implementation was written separately from src/boolean_sum.py.  Direct
Boolean enumeration and explicit square-zero multiplication are its finite
oracles.  All loops are fixed to r<=3, k<=3, or one four-variable premise
counterexample; no general polynomial-time SAT claim is made.

Run: python -B experiments/check_weighted_identity.py
Only results/weighted-identity-checks.json is written, atomically/read back.
The identities are audited, not the paper's claimed Lean artifacts or priority.
"""
import hashlib
import itertools
import json
from pathlib import Path
import random
import sys
from datetime import datetime, timedelta, timezone

RNG = random.Random(2026120211)
MODULUS = 0b10011
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from boolean_sum import GF2Extension, boolean_sum as production_boolean_sum

def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= MODULUS
    return result

def power(a, n):
    result = 1
    while n:
        if n & 1:
            result = mul(result, a)
        a = mul(a, a)
        n >>= 1
    return result

def inv(a):
    assert a
    return power(a, 14)

def dot(a, b):
    result = 0
    for x, y in zip(a, b):
        result ^= mul(x, y)
    return result

def inverse(matrix):
    n = len(matrix)
    rows = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next((i for i in range(col, n) if rows[i][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = inv(rows[col][col])
        rows[col] = [mul(scale, x) for x in rows[col]]
        for i in range(n):
            if i != col and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [x ^ mul(factor, y) for x, y in zip(rows[i], rows[col])]
    return [row[n:] for row in rows]

def padd(a, b):
    return [x ^ y for x, y in zip(a, b)]

def pscale(a, value):
    return [mul(x, value) for x in a]

def pmul(a, b):
    n = len(a)
    out = [0] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b[:n-i]):
            out[i+j] ^= mul(x, y)
    return out

def pinv(a):
    n = len(a)
    result = [inv(a[0])] + [0] * (n-1)
    for h in range(1, n):
        total = 0
        for i in range(1, h+1):
            total ^= mul(a[i], result[h-i])
        result[h] = mul(result[0], total)
    return result

def pdet(matrix, k):
    rows = [[value[:] for value in row] for row in matrix]
    n = len(rows)
    result = [1] + [0] * k
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col][0])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        value = rows[col][col]
        result = pmul(result, value)
        scale = pinv(value)
        rows[col] = [pmul(scale, entry) for entry in rows[col]]
        for i in range(col+1, n):
            factor = rows[i][col]
            rows[i] = [padd(entry, pmul(factor, other))
                       for entry, other in zip(rows[i], rows[col])]
    return result

def series_product(z, coefficients, k):
    result = [1] + [0] * k
    for coordinate, coefficient in zip(z, coefficients):
        factor = pscale(coordinate, coefficient)
        factor[0] ^= 1
        result = pmul(result, factor)
    return result

def regular_value(W, constants, r, k):
    D = [[W[i][j] for i in range(r)] for j in range(r)]
    Dinv = inverse(D)
    assert Dinv is not None
    result = 0
    for subset in range(1 << k):
        s = [[0] * (k+1) for _ in range(r)]
        free = [[0, (subset >> i) & 1] + [0] * (k-1) for i in range(k)]
        for h in range(1, k+1):
            residual = [series_product(s + free, [row[j] for row in W], k)[h]
                        for j in range(r)]
            for i in range(r):
                s[i][h] ^= dot(Dinv[i], residual)
        z = s + free
        for j in range(r):
            assert series_product(z, [row[j] for row in W], k) == [1] + [0] * k
        P0 = series_product(z, constants, k)
        Jlift = []
        for j in range(r):
            row = []
            for i in range(r):
                entry = pscale(s[i], mul(W[i][j], W[i][j]))
                entry[0] ^= W[i][j]
                row.append(entry)
            Jlift.append(row)
        result ^= pmul(P0, pdet(Jlift, k))[k]
    return result

def interpolate_value(W, constants, r, k):
    samples = []
    for parameter in range(16):
        perturbed = [row[:] for row in W]
        for i in range(r):
            perturbed[i][i] ^= parameter
        D = [[perturbed[i][j] for i in range(r)] for j in range(r)]
        if inverse(D) is not None:
            samples.append((parameter, regular_value(perturbed, constants, r, k)))
            if len(samples) == len(W) + 1:
                break
    assert len(samples) == len(W) + 1
    result = 0
    for parameter, value in samples:
        weight = 1
        for other, _ in samples:
            if other != parameter:
                weight = mul(weight, mul(other, inv(parameter ^ other)))
        result ^= mul(weight, value)
    return result

def brute_value(W, constants, r):
    result = 0
    for assignment in range(1 << r):
        value = 1
        for row, constant in zip(W, constants):
            factor = constant
            for j, coefficient in enumerate(row):
                if (assignment >> j) & 1:
                    factor ^= coefficient
            value = mul(value, factor)
        result ^= value
    return result

def squarezero_mul(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if not a & b:
                result[a | b] = result.get(a | b, 0) ^ mul(x, y)
    return {a: x for a, x in result.items() if x}

def squarezero_value(W, constants, r):
    m = len(W)
    result = {0: 1}
    for i, value in enumerate(constants):
        result = squarezero_mul(result, {0: 1, 1 << i: value})
    for j in range(r):
        column = {0: 1}
        for i in range(m):
            column = squarezero_mul(column, {0: 1, 1 << i: W[i][j]})
        column.pop(0, None)
        result = squarezero_mul(result, column)
    return result.get((1 << m) - 1, 0)

def literal_true(literal, assignment):
    normal, rhs = literal
    return (normal & assignment).bit_count() % 2 == rhs

def numeric_factors(clauses, weights, r):
    W, constants = [], []
    for clause, values in zip(clauses, weights):
        row, constant = [0] * r, 0
        for (normal, rhs), weight in zip(clause, values):
            constant ^= mul(weight, 1 ^ rhs)
            for j in range(r):
                if (normal >> j) & 1:
                    row[j] ^= weight
        W.append(row)
        constants.append(constant)
    return W, constants

def run_checks():
    global RNG
    RNG = random.Random(2026120211)
    production_field = GF2Extension(4, modulus=MODULUS)
    production_stats = {}
    engine_crosschecks = 0

    def check_engine(W, constants, r, k, expected):
        nonlocal engine_crosschecks
        stats = {}
        forms = tuple((constant,) + tuple(row) for row, constant in zip(W, constants))
        assert production_boolean_sum(forms, r, production_field, stats) == expected
        assert stats['max_parameter'] == k
        assert stats['max_series_length'] <= k + 1
        for key, value in stats.items():
            if key.startswith('max_'):
                production_stats[key] = max(production_stats.get(key, 0), value)
            else:
                production_stats[key] = production_stats.get(key, 0) + value
        engine_crosschecks += 1
    assert all(mul(a, inv(a)) == 1 for a in range(1, 16))
    matrices = regular_count = singular_count = 0
    for r in (1, 2, 3):
        for k in (0, 1, 2, 3):
            for trial in range(12):
                W = [[RNG.randrange(16) for _ in range(r)] for _ in range(r+k)]
                if trial % 2 == 0:
                    W[0] = [0] * r
                constants = [RNG.randrange(16) for _ in W]
                expected = brute_value(W, constants, r)
                assert squarezero_value(W, constants, r) == expected
                D = [[W[i][j] for i in range(r)] for j in range(r)]
                if inverse(D) is None:
                    singular_count += 1
                else:
                    regular_count += 1
                    assert regular_value(W, constants, r, k) == expected
                assert interpolate_value(W, constants, r, k) == expected
                check_engine(W, constants, r, k, expected)
                matrices += 1
    cores = satisfiable = unique_selection_witnesses = recovered = recovery_evaluations = 0
    for r in (1, 2, 3):
        for k in (0, 1, 2):
            for _ in range(10):
                clauses = []
                for i in range(r+k):
                    clause = [(1 << i, RNG.randrange(2))] if i < r else []
                    for _ in range(RNG.randrange(3)):
                        clause.append((RNG.randrange(1 << r), RNG.randrange(2)))
                    clauses.append(clause)
                sat = any(all(any(literal_true(lit, a) for lit in clause)
                              for clause in clauses) for a in range(1 << r))
                nonzero_coefficient = False
                for selection in itertools.product(*clauses):
                    count = sum(all(literal_true(lit, a) for lit in selection)
                                for a in range(1 << r))
                    if count % 2:
                        assert count == 1
                        nonzero_coefficient = True
                        unique_selection_witnesses += 1
                        break
                assert nonzero_coefficient == sat
                if sat:
                    for attempt in range(32):
                        weights = [[RNG.randrange(16) for _ in clause] for clause in clauses]
                        W, constants = numeric_factors(clauses, weights, r)
                        if brute_value(W, constants, r):
                            break
                    else:
                        raise AssertionError('All bounded witness-start trials were zero')
                    for i, clause in enumerate(clauses):
                        for chosen in range(len(clause)):
                            trial_weights = [values[:] for values in weights]
                            trial_weights[i] = [int(j == chosen) for j in range(len(clause))]
                            W, constants = numeric_factors(clauses, trial_weights, r)
                            value = interpolate_value(W, constants, r, k)
                            recovery_evaluations += 1
                            assert value == brute_value(W, constants, r)
                            check_engine(W, constants, r, k, value)
                            if value:
                                weights = trial_weights
                                break
                        else:
                            raise AssertionError('No nonzero unit-vector specialization')
                    selected = [clause[values.index(1)]
                                for clause, values in zip(clauses, weights)]
                    models = [a for a in range(1 << r)
                              if all(literal_true(lit, a) for lit in selected)]
                    assert len(models) == 1
                    assert all(any(literal_true(lit, models[0]) for lit in clause)
                               for clause in clauses)
                    recovered += 1
                satisfiable += sat
                cores += 1
    # Full total rank is not the matched-clause hypothesis.  These four
    # normalized ordinary clauses have total rank four but deficiency one.
    # The final (z OR w) factor alone sums to zero on its two coordinates.
    counter = [[(1,1),(2,1)], [(1,1),(2,0)], [(1,0),(2,1)], [(4,1),(8,1)]]
    counter_models = [a for a in range(16)
                      if all(any(literal_true(lit,a) for lit in clause)
                             for clause in counter)]
    counter_coefficients = []
    for selected in itertools.product(*counter):
        counter_coefficients.append(sum(all(literal_true(lit,a) for lit in selected)
                                        for a in range(16)) % 2)
    deficiency = 0
    for mask in range(16):
        span = {0}
        for i, clause in enumerate(counter):
            if mask & (1 << i):
                for normal, _ in clause:
                    span |= {value ^ normal for value in tuple(span)}
        deficiency = max(deficiency, mask.bit_count() - (len(span).bit_length()-1))
    assert len(counter_models) == 3 and not any(counter_coefficients) and deficiency == 1
    report = {
        'scope': 'Independent bounded audit, not full implementation or proof certification',
        'field': 'GF(16), modulus x^4+x+1',
        'seed': 2026120211,
        'matrix_cases': matrices,
        'regular_pivot_cases': regular_count,
        'singular_pivot_cases': singular_count,
        'pivot_classification_note':'The regular/singular counts concern the first r rows; the production engine may select another invertible minor.',
        'r_values': [1,2,3], 'k_values': [0,1,2,3],
        'row_allocation_mismatches': 0,
        'regular_series_mismatches': 0,
        'singular_interpolation_mismatches': 0,
        'witness_criterion_cores': cores,
        'satisfiable_cores': satisfiable,
        'unique_original_literal_selection_witnesses': unique_selection_witnesses,
        'witness_criterion_mismatches': 0,
        'witness_recoveries_verified': recovered,
        'recovery_unit_specialization_evaluations': recovery_evaluations,
        'recovery_failures': 0,
        'rank_without_matched_clauses_counterexample': {
            'variables':4, 'clauses':4, 'total_normal_rank':4,
            'maximum_deficiency':deficiency, 'satisfying_assignments':len(counter_models),
            'formal_weighted_sum_nonzero':False,
            'shows_matched_core_premise_is_necessary':True,
        },
        'reference_date':'2026-11-23',
        'reference':'https://airaxiv.com/papers/view/2611.0031/',
        'reference_lean_artifacts_checked':False,
        'reference_implementation_used':False,
        'priority_claimed':False,
        'production_engine_crosschecks':engine_crosschecks,
        'production_engine_mismatches':0,
        'production_engine_stats':production_stats,
    }
    return report

def main():
    report = run_checks()
    report['timestamp'] = datetime.now(timezone(timedelta(hours=8))).isoformat()
    checked_paths = [Path(__file__).resolve(), ROOT/'notes'/'2026-12-02-weighted-core.md',
                     ROOT/'src'/'boolean_sum.py', ROOT/'tests'/'test_weighted_sat.py']
    report['sha256'] = {path.relative_to(ROOT).as_posix():hashlib.sha256(path.read_bytes()).hexdigest()
                        for path in checked_paths}
    destination = ROOT/'results'/'weighted-identity-checks.json'
    from run_validation import atomic_write
    atomic_write(destination, json.dumps(report, indent=2) + '\n')
    assert json.loads(destination.read_text(encoding='utf-8')) == report
    print(json.dumps(report, indent=2))
    print('SAVED_REPORT', destination.relative_to(ROOT).as_posix())

if __name__ == '__main__':
    main()
