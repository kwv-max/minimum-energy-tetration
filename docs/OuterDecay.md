# 두 바깥 호의 지수 감쇠

[outer_of_parts](../TetrationEnergy/Transport.lean#L140)는 같은 에너지 상한을 만족하는 모든 허용 자료에 공통인 $`\beta>0`$를 준다. $`f(z)=\exp(Lz)`$, $`0\le m\le1`$, $`Y>0`$, $`L\ge0`$, $`LY\le\pi`$, $`\max(m,1-m)<Y`$를 가정한다. 위아래 고정점의 호는 고정하며 두 배 반지름에서도 [Radius](../TetrationEnergy/DiskOverlap.lean)의 부등식이 성립하도록 잡는다.

## 약미분에서 부분적분까지

이 절은 [PartsOnUnit](../TetrationEnergy/Transport.lean#L22)의 **수기 증명**이다. [Lean 증명](../TetrationEnergy/UnitParts.lean)에서는 연속 절단함수로 시험함수를 만들고 지배수렴을 적용해 같은 공식을 직접 얻었다.

연속한 두 성분을 $`v=u_i,\ w=u_{i+1}`$라 하자. 성분 번호는 1부터 시작한다. 둘 다 단위구간에서 적분 가능하다. $`A(x)=\int_0^x w`$라 두면 $`A`$는 절대연속이다. 양 끝에서 0인 임의의 $`C^1`$ 시험함수 $`\phi`$에 대해 약미분 식과 $`A`$의 부분적분 식을 빼면 $`\int_0^1(v-A)\phi'=0`$이다.

연속함수 $`b`$를 구간 밖에 상수로 연장하고 $`\phi(x)=\int_0^x(b(s)-\int_0^1 b)\,ds`$를 대입한다. $`c=\int_0^1(v-A)`$라 두면 $`\int_0^1(v-A-c)b=0`$이다. 연속인 조각별 선형 함수로 $`[0,t]`$의 지시함수를 0과 1 사이에서 근사하고 지배수렴을 쓰면 모든 $`t`$에 대해 $`\int_0^t(v-A-c)=0`$이다. 따라서 $`v=A+c`$가 거의 모든 곳에서 성립한다.

푸비니 정리로 $`\int_0^1 A=\int_0^1(1-x)w(x)\,dx`$이므로 모든 $`t`$에서

```math
 A(t)+c=\int_0^1 v(x)\,dx+\int_0^1 (x-\mathbf 1_{x>t})w(x)\,dx .
```

우변이 코드의 **traceAt**이다. 따라서 두 끝값도 정확히 일치한다. 이 대표와 복소 $`C^1`$ 함수 $`p`$의 곱에 미적분학 기본정리를 적용하면 $`[p(A+c)]_t^m=\int_t^m(p'v+pw)`$다. 0차에서는 두 커널의 차로 원시함수가 $`1+\int_0^t u_1`$이며 상수 $`p`$만 필요하다.

## Lean으로 검증한 나머지 과정

1. $`T_x(z)`$를 $`x`$에서 $`k-1`$차까지 전개한 다항식이라 하자. [부분적분의 합](../TetrationEnergy/Transport.lean#L46)에서 이웃한 항이 상쇄된다.
   ```math
   T_m(z)-T_t(z)=\int_t^m\frac{(z-x)^{k-1}}{(k-1)!}u_k(x)\,dx.
   ```
   양 끝에서 거리가 $`r`$ 이하면 적분의 절댓값은 $`\|u_k\|_2r^{k-1}/(k-1)!`$ 이하다. $`\max(Y/2,m,1-m)<r<Y`$로 잡으면 [에너지 상한](../TetrationEnergy/Recenter.lean)에서 $`O(\log k)(r/Y)^k`$를 얻는다.
2. [끝점 접합식](../TetrationEnergy/EndpointJets.lean)으로 $`E_k=T_1\circ f-f'T_0`$의 0차부터 $`k-1`$차까지 0에서 사라진다. [최대절댓값 원리](../TetrationEnergy/EndpointDecay.lean)로 반지름을 절반으로 줄이면 상한에 $`2^{-k}`$가 붙는다. 1번과 합치면 실제 오차 $`F_k=T_m\circ f-f'T_m`$가 0 근방에서 지수적으로 작아진다.
3. [공통 영역](../TetrationEnergy/Lens.lean) $`\{|z-m|<Y,\ |f(z)-m|<Y\}`$ 안에서 허수부를 줄인 뒤 실축을 따라 0까지 갈 수 있다. [원환 위의 최대절댓값 원리](../TetrationEnergy/Annulus.lean)를 $`F_k(z)^n/(z-x)^k`$에 적용해 감쇠를 [콤팩트 집합 전체로 전달](../TetrationEnergy/Propagation.lean)한다. 두 호의 합집합에서 $`|F_k|\le C\log k\,e^{-\beta k}`$이다. $`\beta`$는 호에 따라 달라질 수 있다.
4. [장벽 계수](../TetrationEnergy/RimTransfer.lean)를 이 감쇠율에 맞게 고른다. [오차 상한](../TetrationEnergy/Transport.lean#L146)에는 실제 원통 적분 분해와 나머지 상한이, [최소해 수렴](../TetrationEnergy/Transport.lean#L158)에는 추가로 크네저 비교함수 조건이 필요하다. [원통 분해와 더 강한 수렴률](SeamRate.md)에서 이 분해를 경로와 좌표에 관한 조건으로 줄였다.
