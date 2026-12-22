# 밑에 따른 단일 차수 수렴의 증명 범위

$`a>1`$을 하나 고정한다. $`G_k`$는 $`g(0)=1`$이고 양 끝의 미분값을 $`k-1`$차까지 접합한 함수 중 $`\int_0^1 |g^{(k)}|^2`$를 최소화한다. [정확한 정의](SingleLean.md)를 따른다. 모든 $`a>1,\ k\ge1`$에서 [유일한 최소해](../TetrationEnergy/Single/General/Results.lean)가 존재하며 차수는 $`2k-1`$ 이하다.

| 밑 $`a`$ | $`k\to\infty`$에서 얻는 해 | 검증 수준 |
|---|---|---|
| $`1<a\le e^{1/e}`$ | 첫 실수 고정점 $`p`$ 아래에서 증가해 $`p`$로 가는 정규화 해 | [Lean 전체 증명](../TetrationEnergy/Single/RealFixed/Conclusion.lean) |
| $`e^{1/e}<a<2`$ | 크네저 해 | [수기 증명](General/SmallAngle.md) |
| $`2\le a\le e`$ | 크네저 해 | [Lean 전체 증명](../TetrationEnergy/Single/Range/Conclusion.lean) |
| $`e<a<a_1`$ | 크네저 해 | [수기 증명](General/SmallAngle.md)과 큰 각도에서의 [구간 산술](General/TraceStrip.md) |
| $`a\ge a_1`$ | 수렴 여부와 극한 선택은 미확정 | 현재 필요한 엄격한 부등식이 성립하지 않는다 |

$`e^{1/e}=1.44466786\ldots`$, $`a_1\approx6.5702980652626\times10^{2729}`$이다. 마지막 수는 근삿값이다. **정확한 $`a_1`$은 포함하지 않는다.** 조건이 깨지는 지점에서 실제 발산이 시작된다고 결론 내릴 수는 없다. $`a\le1`$은 이 표의 문제 설정 밖이다.

속도는 $`[0,1]`$에서, [복원한 테트레이션](General/Recovery.md)은 높이 $`(-2,\infty)`$ 안의 각 콤팩트 구간에서 균등수렴한다. 고정한 임의 차수의 도함수와, 같은 제약 아래 에너지가 최솟값의 고정 배수 이하인 함수열에도 성립한다. 상수는 밑과 미분 차수, 허용 배수에 의존한다.

## 실수 고정점이 있는 쪽

[포아송 계수 증명](General/RealFixed.md)은 두 실수 고정점이 합쳐지는 임계 밑까지 포함한다. 이 범위에서는 높이 전체에서 오차를 일괄 제어한다. 예를 들어 $`a=\sqrt2`$이면 $`p=2`$이고 더 큰 고정점은 $`q=4`$다. $`a=e^{1/e}`$이면 $`p=e`$다.

* [Lean으로 확인한 상한](../TetrationEnergy/Single/RealFixed/Geometric/Conclusion.lean)은 $`p<q`$일 때 $`O(k(p/q)^k)`$, 임계 밑에서는 $`O(1/k)`$이다. 높이 전체의 모든 고정 차수 도함수까지 적용된다. 예를 들어 $`\sqrt2`$는 $`O(k/2^k)`$이다.
* [강화한 수기 상한](General/Faster.md)은 $`p<q`$일 때 $`O(k^{-1/2}(p/q)^k)`$, 임계 밑에서는 어떤 $`c>0`$에 대해 $`O(e^{-c\sqrt k})`$이다. 최적 수렴률은 별개다.
* [밑에 공통인 수기 상한](General/UniformBase.md)은 이 구간 전체에서 $`C_{M,m}\exp(-c\sqrt k)`$이다. 차수마다 밑을 바꿔도 같은 밑의 정답과 비교할 수 있다.
* [밑에 공통인 Lean 정리](../TetrationEnergy/Single/RealFixed/Uniform/Conclusion.lean)는 속도의 고정 차수 미분과 복원한 높이 함수값에 $`C/k`$를 준다. 높이 전체와 모든 $`1<a\le e^{1/e}`$에 같은 상수를 쓸 수 있다.

## 에너지와 별개로 해를 고르는 조건

[정확한 경계](../TetrationEnergy/Single/Above/Sharp.lean)는 $`a>1`$에서 충분히 높은 곳의 $`\log T'`$ 볼록성이 해를 유일하게 정할 필요충분조건이 $`a\le e^{1/e}`$임을 보인다. 이쪽에서는 [선택한 해와 보간 공식](General/Selection.md)이 최소해의 극한과 일치한다. 임계 밑에서는 $`T`$가 충분히 높은 곳에서 오목하다는 조건으로도 충분하다.

임계 밑보다 크면 전 구간에서 증가율의 로그가 엄격히 볼록한 서로 다른 $`C^3`$ 해가 연속체만큼 있다. [구성과 실해석적 강화](General/AboveConvex.md)의 §§1–3에서 해의 존재와 서로 다름을 Lean으로 검증했다. §4는 문헌의 매장 정리를 사용하는 수기 증명이다. 이 결과는 해결되지 않은 밑에서 에너지 최소해가 발산한다는 근거가 되지 않는다.

## 복소 고정점이 있는 쪽

$`0<\theta<\pi`$에 대해
```math
 \ell=\log(\theta/\sin\theta),\qquad
 a(\theta)=\exp(\exp(\ell-\theta\cot\theta)),\qquad
 \nu=\frac{2\pi\theta}{\theta^2+\ell^2}.
```
$`a(\theta)`$는 엄격히 증가한다. $`\nu=3/2`$의 유일한 해를 $`\theta_1`$이라 놓고 $`a_1=a(\theta_1)`$로 정의한다. [Lean의 경계 정리](../TetrationEnergy/Single/General/TraceCut.lean)는 $`2.75457096<\theta_1<2.75457097`$, $`6285.635<\log a_1<6285.639`$, 그리고 $`\nu-1>1/2\iff a<a_1`$을 보인다. 이 정리가 증명하는 것은 적용 조건과 그 경계다.

1. **밑 $`2`$에서 $`e`$까지**는 [12개 닫힌 구간](../TetrationEnergy/Single/Range/Rows.lean)으로 덮어 모든 실수에 대한 부등식을 Lean에서 검증했다. [오차 상한](../TetrationEnergy/Single/Range/Rate.lean)은 $`O_a(k^{-2(\nu-1)})`$이다.
2. **수기 증명의 기하 부분**은 [$`0<\theta\le\pi/2`$](General/SmallAngle.md), [$`\pi/2\le\theta\le1.73`$](General/Beyond.md), [$`1.7\le\theta\le2.712`$](General/Strip.md)와 [$`2.712\le\theta\le2.755`$](General/TraceStrip.md)에서 확인했다. [기존 가중치의 경계](../TetrationEnergy/Single/General/WeightCut.lean)는 $`\theta\approx2.71196165`$다. 큰 각도에서는 [띠 좌표의 보정](General/Correction.md)을 쓴다.
3. **수기 증명의 수렴 부분**은 [극한의 분류](General/Lift.md), [푸리에 부등식](General/WeightedSymbol.md), [끝값을 빼는 보정](General/Trace.md), [실제 최소해로의 전달](General/VerticalCut.md)을 결합한다. 원래 가중치의 경계에서 생기는 빈틈은 양쪽 복소 고정점에서 다항식과 같은 값을 갖는 일차식을 빼서 처리했다. 이 경로의 전체 논증은 Lean 검증이 남아 있다.

## 재검증

[Lean 빌드 및 커널 재검사](../README.ko.md#재검증)는 Python과 독립이다. 전체 빌드에서 682개 모듈의 선언 10,905개를 검사했고 새 환경에서 의존 정리까지 재검증했다. 큰 각도의 기하 부등식은 프로젝트 폴더에서 python-flint로 다시 검사할 수 있다.

```powershell
python -B checks/real_fixed.py
python -B checks/height_interpolation.py
python -B checks/above_convex.py
python -B checks/sector_above.py
python -B checks/strip_certificate.py --jobs 3 --bits 112
python -B checks/strip_certificate.py --jobs 3 --bits 192
```

[실제 최소해의 검산](../checks/real_fixed.py)은 [두 계산법](General/RealFixed.md#7-중점에서-독립적으로-검산하는-방법)으로 다섯 밑의 4차부터 128차까지 선택한 여덟 차수를 대조한다. [높이 검산](../checks/height_interpolation.py)과 [비유일성 검산](../checks/above_convex.py)은 위의 두 종류의 높이 공식을 확인한다.

[작은 각도의 검사](../checks/sector_above.py)는 $`[\pi/2,1.73]`$을 두 정밀도에서 다룬다. [큰 각도의 검사](../checks/strip_certificate.py)는 $`[1.7,2.755]`$의 1,376개 각도 구간을 덮으며 가운데 부등식은 분할 전 상자를 포함해 373,778개를 확인했다. 이 계산에서 $`2.755>\theta_1`$까지 검사한 부분은 기하 조건에 한정된다.
