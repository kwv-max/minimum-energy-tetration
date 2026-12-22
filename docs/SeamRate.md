# 두 원통 적분과 최소해의 오차

[최종 정리](../TetrationEnergy/UniformRate.lean#L61)는 조건부다. [바깥 호의 기하 조건](OuterDecay.md)에 더해 [Charts](../TetrationEnergy/SeamError.lean#L64), [Comparison](../TetrationEnergy/JetTransfer.lean)이 성립하면 다중 차수 최소해 $`g_k`$에 대해

```math
\sup_{0\le x\le1}|g_k(x)-G(x)|\le R\,\frac{\log k}{k\sqrt{k}}
```

가 충분히 큰 모든 $`k`$에서 성립한다. $`R`$은 $`x,k`$와 무관하다. 대상은 정규화한 속도다.

## 오차가 어디서 나오는가

$`f(z)=e^{Lz}`$, $`D=\alpha'`$, $`w=e^{2\pi i\alpha}`$, $`G(x)=D(0)/D(x)`$로 쓴다. $`P`$는 중심 $`m`$의 절단 다항식, $`J=P\circ f-f'P`$다. 평가점 $`y`$는 $`x`$ 또는 $`f(x)`$다. 다음 밀도를 쓴다.

```math
K(z)=\frac{D(z)^2w(z)}{D(x)}
\left(\frac1{w(z)-w(y)}-\frac1{w(z)-w(1)}\right).
```

[두 극 제거](../TetrationEnergy/CylinderPoles.lean#L86)에서 $`w'(v)=2\pi iD(v)w(v)`$를 쓴다. $`y\ne1`$일 때 $`(z-y)(z-1)K(z)/(y-1)`$의 두 특이점은 제거된다. $`y=1`$이면 밀도는 0이다. [경로의 코시 정리와 감김수](../TetrationEnergy/Seam.lean#L73)를 전제로

```math
\oint KP\,dz=\frac{D(y)P(y)-D(1)P(1)}{D(x)}.
```

두 변의 방향이 반대여서 $`w(f)=w,\ D(f)f'=D`$를 대입하면 [적분의 차](../TetrationEnergy/PairedChart.lean#L19)에 $`J`$가 인수로 나온다. 위아래 끝 적분을 $`I_+,I_-`$, 중간 적분을 $`I_0`$로 쓰면 [정확한 분해](../TetrationEnergy/SeamError.lean#L37)는

```math
g_k(x)-G(x)=I_++I_-+
\underbrace{I_0-\Delta_x+(g_k(x)-P(x))+
 \frac{D(1)}{D(x)}(P(1)-L)}_{E_k(x)}.
```

$`y=x`$이면 $`\Delta_x=0`$, $`y=f(x)`$이면 $`\Delta_x=D(y)J(x)/D(x)`$다. $`g_k(1)=L`$이어도 $`P(1)=L`$은 보장되지 않는다. [네 항의 합](../TetrationEnergy/SeamError.lean#L76)은 균등하게 $`O(\log k\,e^{-\beta k})`$다.

## 추가로 얻은 수렴률

각 끝의 적분함수는 $`C\log k\,t^2 e^{-kct^2}`$로 제어된다. $`v=\sqrt{kc}`$로 두면 $`vt\le e^{v^2t^2/2}`$이므로

```math
\int_0^1 t^2e^{-v^2t^2}dt
\le v^{-3}\int_0^1 v^2t e^{-v^2t^2/2}dt
=v^{-3}(1-e^{-v^2/2})\le v^{-3}.
```

[이 적분](../TetrationEnergy/GaussianArc.lean#L37)이 기존 상한에서 $`1/\sqrt{k}`$만큼 더 줄이는 단계다. 두 끝 경로와 장벽 계수는 차수에 따라 바뀌지 않는다.

## Lean에서 실제 크네저 좌표에 연결할 사항

[수기 증명](Convergence.md) 2~3절과 6절에서 아래의 경로와 좌표를 다룬다.

- **경로**. $`0<m<1`$인 경우 $`x\ge m`$에서는 실수축 근처만 왼쪽으로 휜 절단선에 $`y=x`$, $`x\le m`$에서는 오른쪽으로 휜 선에 $`y=f(x)`$를 쓰는 방안이 있다. 두 영역 각각에서 $`y,1`$은 내부에 있어야 한다. 두 변과 그 상이 양의 방향 경계를 이루고 코시 적분이 사라지며 두 감김수가 1임을 확인해야 한다.
- **좌표**. [Poles](../TetrationEnergy/CylinderPoles.lean#L20)와 [Cut](../TetrationEnergy/PairedChart.lean#L65)은 차수나 다항식에 의존하지 않는다. 두 점의 원통 좌표값이 중복되지 않고, 두 극 밖에서 밀도가 모서리까지 연속이어야 한다. 끝에서는 0으로 가는 $`w`$ 또는 $`1/w`$가 $`O(t^4)`$, 두 아벨 도함수가 $`O(t^{-1})`$이며 분모가 균일하게 분리되어야 한다. 모서리에서 도함수의 값 자체는 적분에 영향이 없도록 0을 배정할 수 있다.
- **다른 입력**. [부분적분](../TetrationEnergy/UnitParts.lean)은 Lean 증명을 마쳤다. 비교함수의 복소 연장과 실제 미분 자료도 남아 있다. 이 단계들이 특정 밑에 대해 전부 검증됐다는 뜻은 아니다.
