# 크네저 아벨 좌표의 수직선 양수성

**수기 증명안.** $`f(z)=a^z,\ a>e^{1/e}`$의 위쪽 주 고정점을 $`P=m+iY,\ \theta=Y\log a`$라 하고 $`0<\theta<\pi/2`$라 한다. 크네저 아벨 함수 $`\alpha`$의 기본 영역
$`H=\{\Re z\ge m,\ |z|\le |P|\}\setminus\{P,\bar P\}`$
에서 정칙성, 단사성, 실축 대칭과 위쪽 영역이 위쪽 반평면으로 가는 성질을 사용한다. [Trappmann–Kouznetsov, 보조정리 4와 정리 5 및 그 구성](https://arxiv.org/pdf/1006.3981#page=9)이 출발점이다. $`1`$이 원래 영역 내부인 $`0<m<1<|P|`$를 가정하고 $`\alpha(1)=0`$으로 둔다.

아래 계산이 주는 결론은
```math
 0\le\arg\alpha'(m+iy)\le 3/2<\pi/2\quad(0\le y<Y).
```
따라서 정규화한 속도 $`G_*=\alpha'(0)/\alpha'`$는 열린 수직선 전체에서 실수부가 양수다. 이는 [Criterion 3](https://arxiv.org/pdf/1006.3981#page=9)의 단조성을 준다. 이 결과는 크네저 좌표의 성질이다. 유한 차수의 최소화 조건에 대한 명제가 아니다.

## 1. 두 경계를 평행하게 만들기

```math
 u=i\log\frac{z-\bar P}{P-z}=x+it,\qquad
 \frac{du}{dz}=\frac{-2Y}{(P-z)(z-\bar P)}.
```
$`u(m)=0`$인 가지를 택한다. 두 원호는 $`x=0,\theta`$로, 위쪽 절반은 $`0<x<\theta,\ t>0`$로 간다. $`F(u)=\alpha(z(u))`$, $`b=\theta/2,\ A=\tan b,\ p(t)=\tanh(t/2)`$라 두자. 왼쪽 $`it`$는 $`m+iYp(t)`$다. 그 상 $`f(z)=|P|e^{i\theta p(t)}`$을 대입하면
```math
 F(\theta+i g(t))=F(it)+1,\qquad
 g(t)=2\,\operatorname{artanh}\frac{\tan(bp(t))}{A}.
```
두 변을 포함한 정칙 연장과 도함수의 비소멸은 [원통의 일대일성](Convergence.md) 2절에서 따른다. 그 부분은 각도 비교를 사용하지 않는다. 실수선에서 $`F'>0`$이다. 실제로 $`F`$는 실수축에서 단사이고 $`F(\theta)-F(0)=1`$이다. $`\psi=\Im\log F'`$의 가지를 바닥에서 0으로 잡는다. $`F'`$가 사라지지 않으므로 $`\psi`$는 조화함수다. $`d=g'(t)>0`$라 두면 $`F'(it)=d F'(\theta+i g(t))`$이다. 양 변의 각도는 같고, 코시–리만 식에서
```math
 \psi(0,t)=\psi(\theta,g(t)),\qquad
 [\psi]_n:=\psi_x(0,t)-d\psi_x(\theta,g(t))=-(\log d)'.
```
가지의 차는 바닥에서 0이고 연속이어서 전체에서 0이다.

## 2. 끝에서 각도가 유계인 이유

$`\lambda=f'(P),\ \ell=\log|\lambda|=\log(\theta/\sin\theta)>0,\ \Lambda=\ell+i\theta`$다. 역함수의 [쾨니히스 선형화](https://www.math.utoronto.ca/tiozzo/docs/MAT1847/Lecture%2010%20-%20Feb%2011%2C%202021.pdf)를 사용하면 $`\xi(P)=0,\ \xi'(P)=1,\ \xi(f(z))=\lambda\xi(z)`$이다. $`\log\xi`$의 가지는 왼쪽 경계에서 오른쪽으로 각도가 $`\theta`$만큼 변하도록 잡는다. 이때
```math
 q=\exp(2\pi i\log\xi/\Lambda)
```
는 두 경계를 붙인 끝의 국소 좌표다. 실제로 $`\log\xi/\Lambda`$에서 왼쪽 곡선은 $`t\to\infty`$일 때 $`(-t+c+O(e^{-t}))/\Lambda`$이고 미분한 오차도 $`O(e^{-t})`$다. 따라서 높은 곳에서는 허수부를 독립변수로 쓸 수 있으며 오른쪽 곡선은 정확히 1만큼 평행이동한 그래프다. 그 사이를 붙이면 뚫린 원판이 나온다.

$`w=e^{2\pi i F}`$는 $`q`$의 유계 정칙함수이므로 0까지 연장된다. $`w(0)\ne0`$이면 국소 로그를 통해 $`F`$가 양 경계에서 같은 극한을 가져 증가량 1과 모순이다. 영점 차수를 $`n`$이라 하면 $`F'=ni/\Lambda+o(1)`$이 띠 폭 전체에서 균일하게 성립한다. $`g(t)=t-\ell+o(1)`$이므로 두 대응점 사이의 선분에 $`F'`$를 적분하면 $`1=ni(\theta-i\ell)/\Lambda=n`$이다. 이로써 $`\psi`$는 유계이고 $`\Im F(it)\to+\infty`$다. 아래쪽은 대칭이다.

## 3. 비교함수와 부등식

$`X=x/\theta,\ y=p(t),\ h=y(1-y^2),\ q_1(t)=p(g^{-1}(t))=\arctan(Ay)/b`$라 쓴다. 비교함수는 다음과 같다.
```math
 B=\frac32\left((1-X)y+Xq_1(t)-\frac3{25}x(\theta-x)h\right).
```
양 경계의 값이 대응하고 바닥에서 0이며 $`B\le3/2`$이다. 먼저
```math
 p''=-h/2,\quad h''=(3y^2-2)h,\quad
 -q_1''/h=\frac{A(1+A^2)}{2b(1+A^2y^2)^2}
 \ge\frac{\sin\theta}{2\theta}\ge0.315.
```
따라서 $`\Delta B/(3h/2)\le-0.26+0.785X-0.6X^2<0`$이다. 여기서는 $`\theta^2\le2.5`$를 썼다.

다음은 경계 미분의 비교다. $`s=p(g(t))=\tan(by)/A,\ v=b/\tan b`$라 하자. $`\operatorname{sinc} u=\sin u/u`$로 쓰고 0에서는 1로 연장한다.
```math
 D=\operatorname{sinc}(b(1-y))\operatorname{sinc}(b(1+y)),\quad
 d=\operatorname{sinc}\theta/D,\qquad
 j=\frac{(\log d)'}h=\frac{\operatorname{sinc}(\theta y)-D}{(1-y^2)D}.
```
$`D`$는 $`r\mapsto \operatorname{sinc}(\theta\sqrt r)`$의 $`[y^2,1]`$ 평균이다. 이 함수는 감소하고 미분의 절댓값은 $`\theta^2/6`$ 이하이다. 이는 $`\operatorname{sinc} u=\int_0^1\cos(ru)\,dr`$로 확인한다. 따라서
```math
 d\ge v,\quad D\ge\operatorname{sinc}\theta\ge0.63,\quad
 0\le j\le\theta^2/(12\cdot0.63).
```
첫 부등식은 평균이 $`y=0`$에서 가장 크다는 사실을 썼다. 다음 세 가지도 성립한다.
```math
 a_1=\frac{q_1-y}{h}\le1/v-1,\qquad
 b_1=\frac{y-s}{h}\ge1-v,\qquad r_1=\frac{s(1-s^2)}{h}\ge v .
```
첫째는 $`\arctan(Ay)/y=A\int_0^1(1+A^2y^2u^2)^{-1}du`$에서 $`y=1`$의 값을 빼고 $`1-y^2`$로 나누면 그 몫이 $`y=0`$에서 최대이기 때문이다. 둘째는 $`\tan(by)/y=b\int_0^1(1+\tan^2(byu))du`$와 $`\tan(byu)\le y\tan(bu)`$를 쓴다. 셋째는 $`vy\le s\le y`$에서 나온다.

$`b\cot b`$는 감소하므로 $`0.78\le v\le1`$이다. $`\sin b-b\cos b=\int_0^b u\sin u\,du\le b^3/3`$과 $`\sin b/b\ge1-b^2/6`$에서 $`1-v\le0.094\theta^2`$다. 그러므로
```math
 \frac{[B]_n}{h}+j
 =\frac32\left(\frac{a_1-db_1}{\theta}-\frac3{25}\theta(1+dr_1)\right)+j<0.
```
실제로 $`a_1-db_1\le(1-v)^2(1+1/v)`$이다. [Lean 검증 범위](../TetrationEnergy/VerticalAngle.lean)는 위 실수 상한들을 입력한 뒤 두 부호를 결정하는 대수 계산과 각도에서 실수부로 가는 마지막 부등식이다.

## 4. 무한 띠에서 비교하기

$`V=\psi-B`$ 또는 $`V=-\psi`$이면 $`\Delta V\ge0,\ [V]_n\ge0`$이다. $`V`$는 유계이고 바닥에서 0이다. $`\tau=(1-X)t+Xg^{-1}(t)`$는 양 변에서 대응한다. $`g(t)-t`$가 유계이고 $`d\ge0.78`$이므로 $`\nabla\tau`$도 유계다. $`\eta=\chi(\tau/R)`$에서 $`\chi`$는 1까지 1, 2 이후 0인 매끄러운 절단함수로 잡는다.

절단함수의 지지집합은 $`\tau=t+O(1)`$에 의해 넓이가 $`O(R)`$이고 $`|\nabla\eta|=O(1/R)`$이다. 양의 부분은 국소적으로 립시츠이므로 매끄러운 근사를 거쳐 $`\eta^2V_+`$를 곱해 부분적분하면 양 변에서 나오는 합은 $`-\int\eta^2 V_+[V]_n\,dt\le0`$이다. 따라서
```math
 \int\eta^2|\nabla V_+|^2\le4\|V_+\|_\infty^2\int|\nabla\eta|^2=O(R^{-1}).
```
극한을 보내면 $`V_+=0`$이다. 이로써 $`0\le\psi\le B\le3/2`$가 된다. 수직선의 $`du/dz=2Y/(Y^2-y_{\rm phys}^2)`$는 양의 실수이므로 $`\Re\alpha'>0`$이고 $`\alpha'(0)=(\log a)\alpha'(1)>0`$에서 $`\Re G_*>0`$이다.

아래쪽 절반은 $`D(\bar z)=\overline{D(z)}`$, $`D=\alpha'`$로 같은 실수부 부등식을 얻는다. 이 논증은 크네저 해를 먼저 사용한다. 최소해의 수렴은 별도의 [정규족 논증](CylinderLimit.md)에서 다룬다.
