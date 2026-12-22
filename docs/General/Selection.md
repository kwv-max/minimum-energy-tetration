# 증가율의 로그가 볼록하면 어느 해가 정해질까?

[밑에 따른 결과](../WeldingIntervals.md) · [실수 고정점](RealFixed.md) · [임계점 위의 반례](AboveConvex.md)

$`L=\log a>0,\ f(t)=e^{Lt}`$. 해는 $`h>-2`$에서 연속이고 엄격히 증가하며
```math
 T(0)=1,\qquad T(h+1)=f(T(h))
```
을 만족한다. 따라서 $`T(-1)=0,\ T(1)=a`$다. 여기서 볼록성을 보는 함수는 $`\log T'`$다. 음수인 $`T`$에도 이 조건을 쓸 수 있다.

**실수 고정점이 있는 구간의 정리.** $`1<a\le e^{1/e}`$에서 단일 차수 최소해의 극한으로 복원한 $`T`$는 $`T'>0`$인 실해석함수다. $`T`$는 엄격히 오목하고 $`\log T'`$는 엄격히 볼록하다. 다른 해 $`S`$가 충분히 큰 높이에서만 $`S'>0`$이고 $`\log S'`$가 볼록해도 $`S=T`$다. 임계 밑에서는 $`S`$가 결국 오목하다는 조건만으로도 충분하다. [Lean의 유일성 정리](../../TetrationEnergy/Single/RealFixed/Shape/Conclusion.lean)

## 1. 극한의 모양

$`p`$는 첫 실수 고정점, $`\mu=Lp=\log p\in(0,1]`$이다. [속도](RealFixed.md) $`H`$는 $`[0,p]`$에서 엄격히 감소한다. 실제로 $`H(0)=1,\ H(p)=0`$이고 $`p`$ 전에는 양수다. $`0\le x<y<p`$에서 양의 할선 기울기가 있다면 $`H(f)=f'H`$와 $`f'`$의 증가성으로 $`f(x),f(y)`$의 기울기는 적어도 그만큼 크다. 이를 반복하면 두 점이 모두 $`p`$로 가므로 $`H'(p)>0`$가 되어 모순이다. 기울기가 0이어도 한 번 반복하면 양수가 된다. [단조성 검증](../../TetrationEnergy/Single/RealFixed/Uniform/Monotone.lean)

$`I=\int_0^1 dt/H(t)`$라 하자. 복원식에서 $`T'=I H(T)`$가 $`(-1,0)`$에 성립하고 실해석성으로 $`h>-1`$까지 이어진다. 따라서 $`T'>0`$이고 엄격히 감소한다. $`T'(h)=T'(h+1)/(L T(h+1))`$로 나머지 구간까지 같다. $`A=\log T'`$라 두면
```math
 A'(h+1)=A'(h)+LT'(h),\qquad
 \lim_{h\to\infty} A'(h)=I H'(p).
```
$`x<y`$에서 $`A'(y+n)-A'(x+n)`$은 $`n`$에 대해 엄격히 감소하면서 0으로 간다. 첫 항이 양수이므로 $`A`$는 엄격히 볼록하다.

## 2. 미분을 쓰지 않는 유일성 조건

```math
 B_\mu(t)=
 \begin{cases}(1-\mu^t)/(1-\mu)&(\mu<1),\\t&(\mu=1).\end{cases}
```
충분히 큰 모든 실수 $`h`$와 $`0<t<1`$에 대해
```math
 S(h+t)-S(h)\ \ge\ B_\mu(t)\{S(h+1)-S(h)\}                    \tag{1}
```
이면 충분하다. 임계 밑에서는 오목성이 바로 (1)을 준다.

먼저 $`\log S'`$가 결국 볼록하다면, $`S(h)<p`$와 한 칸 이동식을 써서 $`u<v\le u+1`$에서
```math
 \frac{\log S'(v)-\log S'(u)}{v-u}
 \le \log L+LS(u)\le\log\mu .
```
따라서 $`S'(h+t)/B_\mu'(t)`$는 감소하거나 일정하다. 두 구간 $`[0,t],[t,1]`$에 코시 평균값 정리를 쓰면 (1)이 나온다.

정수 표본 $`u_n=S(n)=T(n)`$은 모두 같으며 $`u_n\uparrow p`$다. $`D_n=u_{n+1}-u_n,\ r_n=(S(n+t)-u_n)/D_n`$, $`b=B_\mu(1-t)`$로 놓자. (1)을 $`n,n+t`$에 적용한다. $`S(n+t+1)-u_{n+1}\ge Lu_{n+1}(S(n+t)-u_n)`$이므로
```math
 B_\mu(t)\le r_n\le \frac{1-b}{1-b+Lu_{n+1}b}\longrightarrow B_\mu(t).
```
$`T`$에도 이 극한이 성립한다. $`S(t)=T(y)`$인 $`y\in(0,1)`$를 골라 반복하면 두 비율이 같아 $`B_\mu(t)=B_\mu(y)`$, 즉 $`t=y`$다. 한 칸 이동과 역이동으로 전 구간에서 같다. [비율의 극한](../../TetrationEnergy/Single/RealFixed/Shape/Fraction.lean) · [유일성](../../TetrationEnergy/Single/RealFixed/Shape/Unique.lean)

## 3. 정수값만으로 높이 계산하기

$`x\in[0,1]`$, 정수 $`n\ge0`$에 대해 $`v_n=L(p-u_n),\ z_n=LD_n`$이다. $`b=B_\mu(x)`$로 놓는다.

1. $`u_0=1,\ u_{j+1}=a^{u_j}`$로 $`u_n,u_{n+1}`$을 구한다.
2. $`c=b/(b+(1-b)e^{-v_n/2})`$를 구한다.
3. $`u_n+cD_n`$에 $`t\mapsto\log(t)/L`$를 $`n`$번 적용한 값을 $`C_n(x)`$로 쓴다.

[Lean으로 검증한 절대오차](../../TetrationEnergy/Single/RealFixed/Interpolation/Conclusion.lean)는
```math
 \boxed{\quad |T(x)-C_n(x)|\le\frac{(a-1)z_n v_n}{96}
  \le\frac{(a-1)\mu}{24(n+2)^3}.\quad}                           \tag{2}
```
왼쪽 상한은 $`(a-1)\mu^{2n+2}(1-1/p)^2/96`$ 이하이기도 하다. $`x=0,1`$이면 정확하다. 보정 없이 $`c=b`$를 쓰면 [기본 보간값](../../TetrationEnergy/Single/RealFixed/Shape/Pullback.lean)은 $`T(x)`$ 이하이고 오차는 $`v_n/\mu\le 2/(n+2)`$다. 이 $`n`$은 최소 에너지에서의 미분 차수 $`k`$와 독립이다.

**보정의 이유.** $`0<x<1`$에서 $`r_j=(T(j+x)-u_j)/D_j,\ \chi(r)=\log(r/(1-r))`$. 지수의 차를 쌍곡사인으로 쓰면
```math
 \chi(r_{j+1})=\chi(r_j)-z_j/2+V(z_jr_j)-V(z_j(1-r_j)),\qquad
 V(w)=\log\frac{\sinh(w/2)}{w/2}.
```
양의 $`w`$에서 $`V`$는 증가하고 $`0\le V(w)\le w^2/24`$다. $`\sinh y/y`$의 양의 급수와 $`(2i+1)!\ge6^i i!`$를 쓰면 된다. 따라서 오른쪽은 $`\chi`$ 좌표에서 두 점의 거리를 줄이지 않는다. $`f'\le\mu\le1`$이므로 $`z_j`$는 감소하고 $`\sum_{j\ge n}z_j=v_n`$이다. §2의 극한과 망원합을 쓰면
```math
 |\chi(r_n)-\chi(b)-v_n/2|\le \sum_{j\ge n}z_j^2/24\le z_n v_n/24 .
```
바로 $`\chi(c)=\chi(b)+v_n/2`$다. 역이동 때 거리가 커지지 않으며 $`(\chi^{-1})'\le1/4,\ D_0=a-1`$이므로 (2)의 첫 부등식이 나온다.

**모든 밑에 공통인 상한.** $`v_0=\mu(1-e^{-\mu}),\ v_{j+1}=\mu(1-e^{-v_j})`$. $`1-e^{-v}\le 2v/(2+v)`$에서 $`v_n\le2/(n+2)`$, $`v_n\le\mu^{n+1}(1-1/p)`$를 얻는다. $`m=n+2,\ S_m=\sum_{j=0}^{m-1}\mu^j`$라 두면 $`v_n S_m\le2\mu^m`$이다. 초기에는 $`v_0\le\mu^2`$이고 이후 $`S_{m+1}=S_m+\mu^m`$을 써서 귀납한다. 순서를 뒤집어 코시–슈바르츠를 적용하면 $`S_m^2\ge m^2\mu^{m-1}`$이다. 따라서
```math
 z_n=v_n-v_{n+1}\le (1-\mu)v_n+\mu v_n^2/2
 \le 2\mu^m(1-\mu^m+\mu^{m+1})/S_m^2\le 2\mu/m^2.
```
[유한합 검증](../../TetrationEnergy/Single/RealFixed/Interpolation/Caps.lean)

## 4. 수치 확인

아래는 $`x=1/2,\ n=32`$에서 반올림한 값이다. 상한은 (2)의 첫 식을 위로 올려 썼고 표의 반올림은 별도다.

| 밑 | 기본 보간값 | 보정값 | 보정식 오차 상한 |
|---|---:|---:|---:|
| $`\sqrt2`$ | 1.243621539125301 | 1.243621627668522 | $`4.13\cdot10^{-15}`$ |
| $`e^{1/e}`$ | 1.254136493416775 | 1.257153076424167 | $`3.91\cdot10^{-7}`$ |

[구간 산술 검산](../../checks/height_interpolation.py)은 $`6/5,\sqrt2,e^{1/e}`$에서 높이 9개와 단계 10개씩 두 방식으로 계산한다. 실수값을 직접 역이동하는 방법과, 작은 차이를 보존하는 비율 역이동 $`r\mapsto\log(1+r(e^{z_j}-1))/z_j`$를 대조했다. 1,024단계도 비율 방식으로 확인했다.
