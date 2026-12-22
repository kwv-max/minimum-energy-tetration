# 가중 경계 노름과 블라슈케 곱을 이용한 푸리에 하한

[단일 차수 증명 §5](../Welding.md)의 경계 노름이 끝점에 몰리는 문제를 다룬다. **원점의 고차 영점을 보존하는 합성으로 양의 방향의 평행이동을 만들면, 주파수에 따라 위상을 바꾸는 승수를 쓸 수 있다.** 기존 실수 이차식이 음수가 되는 지수에서도 이 방법은 작동한다.

아래 결과는 복소해석과 푸리에 해석을 이용한 조건부 정리다. $`0<\delta<\pi`$이면 $`1<\nu\le2`$도 포함한다. §2의 가정 아래 경계 노름이 0으로 간다는 것을 증명한다. 일반 밑에서 그 가정이 성립하는지와 실제 최소해가 수렴하는지는 별개의 문제다. 이 글의 새 논증은 Lean으로 형식화하지 않았다.

## 1. 매개변수와 가중치

$`0<\theta<\pi`$에서 다음을 정의한다.

```math
 \ell=\log\frac{\theta}{\sin\theta},\quad
 \Lambda=\ell+i\theta,\quad
 \beta=1-\frac{\Lambda}{2\pi i},\quad d=\Re\beta=1-\frac{\theta}{2\pi},
 \quad\Delta=\frac{\Lambda}{\beta}=u+i\delta,\quad
 \nu=\frac{2\pi\theta}{|\Lambda|^2},\quad \sigma=\nu-1 .
```

이 글에서는 $`0<\delta<\pi`$를 가정한다. $`1/2<d<1`$이고 $`u=\ell/|\beta|^2>0`$이다. 다음 두 항등식은 각각 $`2\pi i/\Delta=2\pi i/\Lambda-1`$의 실수부와 $`2\pi+\delta=2\pi d/|\beta|^2`$에서 얻는다.

```math
 \sigma=\frac{2\pi\delta}{u^2+\delta^2}>0,\qquad
 \delta+\frac{u^2}{2\pi+\delta}=\frac{2\pi(1-d)}{d}.             \tag{1}
```

가중치의 지수 $`r`$와 위상 $`\gamma`$를 다음 조건으로 고정한다.

```math
 A=1+r,\qquad d<A\le1,\qquad
 \frac{A}{\sigma}\notin\mathbb Z,\qquad
 \gamma=\pi(1-A)=-\pi r\in[0,\pi/2).                            \tag{2}
```

$`A`$는 여기서 실수다. $`(d,1]`$에서 피해야 할 수는 유한 개이므로 이런 선택은 항상 가능하다. 특히 $`\sigma>d`$이면 $`d<A<\min(1,\sigma)`$로 잡을 수 있다. 이 추가 부등식이 내부 극한을 다룰 때 왜 유용한지 §7에서 설명한다.

## 2. 끝점 집중을 배제하는 정리

$`0<T<\pi,\ a=e^{iT}`$라 두고 다음 좌표를 쓴다.

```math
 D(w)=(w-a)(w-\bar a),\quad D_e(w)=D(w)/w^2,\quad
 \chi(\zeta)=\frac{a-e^\zeta}{1-a e^\zeta},\qquad
 w_j(x)=\chi(x+ij)\quad(j=0,\pi).
```

$`\chi`$는 $`0<\Im\zeta<\pi`$를 단위원판으로 보낸다. $`w_0`$는 $`-1`$을 지나는 왼쪽 호, $`w_\pi`$는 $`1`$을 지나는 오른쪽 호를 그린다. 양쪽 모두 $`x\to-\infty`$에서 $`a`$, $`x\to+\infty`$에서 $`\bar a`$로 가며
```math
 w_j(-x)=\overline{w_j(x)},\qquad
 \frac{|dw_j|}{|D(w_j)|}=\frac{dx}{2\sin T}.                    \tag{3}
```
실제로 $`\chi'(\zeta)/D(\chi(\zeta))=1/(a-\bar a)=1/(2i\sin T)`$이다.

실수 $`b`$에 대해 $`D_i^b`$는 $`D(0)=1`$에서 로그를 0으로 정한 내부 거듭제곱, $`D_e^b`$는 $`D_e(\infty)=1`$에서 같은 방법으로 정한 외부 거듭제곱이다. 두 제곱근을
```math
 S_i=-D_i^{1/2},\qquad S_e=wD_e^{1/2}
```
로 정한다. 둘 다 제곱하면 $`D`$이고, 왼쪽 호에서 $`S_i=S_e`$, 오른쪽 호에서 $`S_i=-S_e`$다. 각 호에서 비가 일정하므로 $`-1,1`$에 대입하면 된다. 원주에서 $`D_e^b=\overline{D_i^b}`$이다.

**정리.** 단위원판의 정칙함수열 $`F_n,G_n`$에 대해 아래 네 조건을 가정한다. 수열의 첨자 $`n`$은 무한대로 가는 양의 정수다. 이하 $`o(1)`$은 따로 명시하지 않으면 $`n\to\infty`$에서의 극한이다. 원주의 적분은 $`w=e^{i\phi}`$에서 $`d\phi`$를 쓴다.

1. 두 함수는 $`F_n(\bar w)=\overline{F_n(w)}`$, $`G_n(\bar w)=\overline{G_n(w)}`$를 만족하고 $`a,\bar a`$를 제외한 닫힌 원판에서 연속이다. 두 끝점 근처의 닫힌 원판 쪽 전체에서 $`|F_n|+|G_n|=O_n(|D|^{1-d})`$이고 $`F_n-G_n`$은 원점에서 $`n`$차 이상으로 사라진다. 다음 노름은 수열 전체에서 유계다.
   ```math
   N_n^2=\int_{-\pi}^{\pi} (|F_n|^2+|G_n|^2)|D|^{2r-1}\,d\phi .
   ```
2. 왼쪽 호에서 $`\mathcal O_n=F_n`$, 오른쪽 호에서 $`\mathcal O_n=G_n`$이라 한다. 푸리에 지수 $`m\ge n`$인 원주 푸리에 성분으로의 직교사영을 $`P_{\ge n}`$이라 하면
   ```math
    \big\|P_{\ge n}(D_e^r\mathcal O_n/S_e)\big\|_2\longrightarrow0.    \tag{4}
   ```
3. $`F_n,G_n`$은 열린 원판에서 국소 균등하게 0으로 간다. 끝점을 피한 닫힌 부분 호에서 왼쪽의 $`G_n`$, 오른쪽의 $`F_n`$은 각각 $`L^2`$로 0에 수렴한다.
4. $`n`$에 무관한 어떤 $`M_0,C>0`$에 대해 $`x<-M_0`$에서 다음 식이 성립한다.
   ```math
   \begin{aligned}
    G_n(w_0(x))&=e^{-\Delta}(1+b_{+,n}(x))
      F_n(\chi(x+\Delta+\epsilon_{+,n}(x)))+E_{+,n}(x),\\
    F_n(w_\pi(x))&=e^{\Delta}(1+b_{-,n}(x))
      G_n(\chi(x+i\pi-\Delta+\epsilon_{-,n}(x)))+E_{-,n}(x).
   \end{aligned}                                                     \tag{5}
   ```
   여기서 오차항들은 측정 가능하고 $`|b_{\pm,n}(x)|+|\epsilon_{\pm,n}(x)|\le C e^x`$이고
   $`\|e^{rx}E_{\pm,n}\|_{L^2(-\infty,-M_0)}\to0`$이다. $`M_0`$는 이동한 점들이 띠의 두 변에서 일정 거리 이상 떨어지도록 크게 잡는다.

그러면 **$`N_n\to0`$** 이다. 특히 이 조건을 만족하면서 $`N_n=1`$인 수열은 없다.

## 3. 주파수별 위상 보정

정리의 증명에 쓸 스칼라 부등식을 먼저 보인다. 실수선의 푸리에 변환은 $`\widehat h(s)=(2\pi)^{-1/2}\int h(x)e^{-isx}\,dx`$이다. 양의 이동 $`h(x+\tau)`$의 승수는 $`e^{is\tau}`$다.

```math
 t=e^{-\pi s},\quad Q=e^{(is-A)\Delta},\quad q=|Q|,\quad
 \mathcal M=(1+t^2)(1+q^2),\quad
 \mathcal B=(1-Q)(1-e^{2\pi i A}t^2\bar Q).                        \tag{6}
```

**보조정리.** 어떤 복소수값 함수 $`k\in C_c^\infty((0,\infty))`$와 $`\varepsilon>0`$가 있어 모든 실수 $`s`$에 대해
```math
 m(s)=1+\int_0^\infty k(\tau)e^{is\tau}\,d\tau,\qquad
 \Re\!\left[e^{i\gamma}m(s)\mathcal B(s)\right]\ge
 \varepsilon\mathcal M(s).                                         \tag{7}
```

**증명.** 먼저 $`x=-s`$가 증가하는 방향에서 편각을 센다. $`Y=ux+A\delta`$라 쓰면 $`Q=q e^{-iY}`$, $`q=e^{\delta x-Au}`$이고 $`t^2=e^{2\pi x}`$다. 두 인수에서 지수항의 절댓값이 1을 지나는 점은 각각 $`x_1=Au/\delta`$, $`x_2=Au/(2\pi+\delta)`$다. (1)에 의해
```math
 Y(x_1)=2\pi A/\sigma,\qquad Y(x_2)+2\pi A=2\pi A/d .
```
(2)와 $`1<A/d<2`$에 의해 두 인수 모두 영점이 없다.

$`N=\lfloor A/\sigma\rfloor`$라 하자. $`x\to-\infty`$에서 두 인수의 편각을 0에서 시작해 연속으로 잇는다. $`|z|<1`$일 때는 $`1-z`$의 실수부가 양수이므로 주편각을 쓸 수 있다. $`|z|>1`$일 때는 $`1-z=-z(1-1/z)`$를 쓴다. 이때 두 인수의 편각은 $`x\to+\infty`$에서 각각
```math
 \pi-Y+2\pi N+o(1),\qquad
 Y+2\pi A-\pi-2\pi+o(1)
```
이다. 실제로 $`0<v<2\pi`$에서 $`1-e^{-iv}`$의 편각은 $`(\pi-v)/2`$, $`1-e^{iv}`$의 편각은 그 음수다. 따라서 교차점에서 $`Y(x_1)`$에서는 $`2\pi N`$, $`Y(x_2)+2\pi A`$에서는 $`2\pi`$를 빼서 $`v`$로 써야 위 가지가 이어진다.

원래 주파수 $`s`$가 증가하는 방향으로 돌아오면 $`\mathcal B/\mathcal M`$의 연속 편각은 $`2\pi(A+N-1)`$에서 0으로 간다. 양 끝 극한값은 각각 $`e^{2\pi i A}`$와 $`1`$이다. 따라서 절댓값은 양의 상수 이상이고 유계다.

```math
 z(s)=\frac{s-i}{s+i}=1-\frac{2}{1-is},\qquad
 \arg z(s)=\pi+2\arctan s .
```
이것은 $`s`$가 증가할 때 단위원을 양의 방향으로 한 번 돈다. 따라서
```math
 e^{i\gamma}z(s)^N\mathcal B(s)/\mathcal M(s)
```
의 연속 편각 $`\psi(s)`$를 양 끝 극한이 $`-\gamma,+\gamma`$가 되도록 잡을 수 있다. 앞에서 계산한 합에서 $`2\pi N`$을 뺀 가지다.

함수 $`2\gamma\arctan(s)/\pi-\psi(s)`$는 양 끝에서 0이므로 $`z(s)`$의 단위원 위 연속함수로 내려간다. 이 실수함수는 $`\Im P(z)`$로 임의로 정밀하게 균등근사할 수 있다. 실제로 $`a_0+\sum(a_j\cos jv+b_j\sin jv)`$는 $`z=e^{iv}`$에서 정칙다항식 $`ia_0+\sum (b_j+ia_j)z^j`$의 허수부이고, 페예르 합은 연속함수에 균등수렴하기 때문이다. $`P(1)`$을 빼서 $`P(1)=0`$으로 해도 허수부 오차는 원래의 두 배 이하다. 오차를 $`\pi/2-\gamma`$보다 작게 잡으면
```math
 \Re\!\left[e^{i\gamma} z^N e^{P(z)}\mathcal B/\mathcal M\right]
```
은 양의 상수 이상이다. 여기서 $`e^{\Re P}`$의 최솟값도 양수다.

$`e^P`$를 $`\sum_{j=0}^m P^j/j!`$로 충분히 가깝게 바꾸면 여전히 양의 하한이 있고 $`z=1`$에서의 값 1도 유지된다. 이렇게 얻은 다항식 승수에서 1을 뺀 것은 $`(1-is)^{-j}`$, $`j\ge1`$의 유한 선형결합이다.
```math
 (1-is)^{-j}=\int_0^\infty e^{is\tau}
        \frac{e^{-\tau}\tau^{j-1}}{(j-1)!}\,d\tau .
```
우변의 핵들의 선형결합을 $`L^1(0,\infty)`$에서 매끄러운 콤팩트 지지 함수로 근사하면 승수의 균등오차는 그 $`L^1`$ 오차 이하다. $`|\mathcal B/\mathcal M|`$가 유계이므로 양의 하한을 유지할 만큼 가깝게 잡으면 (7)을 얻는다. $`\square`$

(2) 아래에서 $`N\ge1`$이면 원래 복소 기호의 편각 변화량의 절댓값이 $`\pi`$보다 크다. 그때 하나의 고정된 위상으로는 양의 실수부를 얻을 수 없다. (2)의 비공명 조건을 빼고 $`A=1,\ \sigma=1/j`$ (양의 정수 $`j`$)로 두면 $`Q=1`$인 실수 주파수까지 있어, 어떤 유계 승수를 곱해도 (7)이 불가능하다. (2)는 그 영점을 피하면서 위상 보정을 가능하게 한다.

## 4. 두 호의 위상을 정하고 노름을 띠로 옮기기

이제 §2의 정리를 증명한다. 수열의 첨자 $`n`$은 필요한 곳에만 쓴다. 내부 로그의 경계 편각 $`b(\phi)=\Im\log D(e^{i\phi})`$는
```math
 b(\phi)=
 \begin{cases}
 \phi & (|\phi|<T),\\
 \phi-\pi & (T<\phi\le\pi),\\
 \phi+\pi & (-\pi\le\phi<-T)
 \end{cases}
```
이다. $`D(e^{i\phi})=2e^{i\phi}(\cos\phi-\cos T)`$이고 $`w=\pm1`$에서 내부 로그가 실수라는 사실로 확인할 수 있다. 원주 위에 홀함수 $`p`$를 다음과 같이 정한다.
```math
 p(\phi)=
 \begin{cases}
 -\gamma\phi/T & (0\le\phi<T),\\
 \gamma(\pi-\phi)/(\pi-T)&(T<\phi\le\pi).
 \end{cases}
```
$`p`$의 점프가 $`2rb`$의 점프와 같으므로 $`p-2rb`$는 원주 위 연속인 구간별 일차함수로 연장된다. 그 사인 계수 $`a_j`$는 구간별 부분적분으로 $`O(j^{-2})`$다. 따라서
```math
 h(w)=\sum_{j\ge1}a_j w^j,\qquad W(w)=e^{h(w)/2}D_i^r(w)
```
라 두면 $`h`$는 닫힌 원판에서 연속이고 $`\Im h=p-2rb`$이다. $`e^{h/2}`$와 그 역수는 유계이며 $`W`$는 실축 대칭이다. 원주에서는
```math
 \frac{W^2}{|W|^2}=e^{ip},\qquad \cos p\ge\cos\gamma>0 .
```
$`x\to-\infty`$에서 $`e^{ip(w_j(x))}`$의 극한은
```math
 \alpha_0=e^{i\gamma},\qquad \alpha_\pi=e^{-i\gamma}.
```
여기와 아래에서 $`p(w)`$는 $`p(\arg w)`$를 뜻한다.

다음을 정의한다.
```math
 U=WF,\quad V=WG,\qquad
 J_n=\frac{U-V}{S_i},\qquad K_n=\frac{\bar W\mathcal O_n}{S_e}
 \quad (|w|=1).
```
$`U/S_i,V/S_i`$는 원판의 하디 공간 $`H^2`$에 속한다. 실제로 끝점 근처 크기가 $`O_n(|D|^{A-d-1/2})`$이고 $`A-d-1/2>-1/2`$이므로 반지름을 1로 보낼 때 $`L^2`$ 지배수렴이 적용된다. 음의 지수인 경우에는 $`|\rho e^{i\phi}-a|^2=(1-\rho)^2+\rho|e^{i\phi}-a|^2`$를 쓰면 된다. 따라서 조건 1에 의해 $`J_n\in w^n H^2`$이고 $`J_n,K_n`$의 경계 $`L^2`$ 노름은 유계다. 특히 $`J_n\rightharpoonup0`$이다.

$`\bar W=D_e^r\overline{e^{h/2}}`$에서 마지막 인자의 푸리에 지수는 모두 0 이하다. 이 인자를 곱하면 지수가 $`n`$ 미만인 항은 여전히 $`n`$ 미만이다. 그러므로 (4)에서
```math
 \|P_{\ge n}K_n\|_2=o(1),\qquad
 \int_{-\pi}^{\pi}\overline{K_n}I_n\,d\phi=o(1)
 \quad(I_n\in w^nH^2,\ \sup_n\|I_n\|_2<\infty).                  \tag{8}
```
여기서 $`I_n`$은 임의의 시험함수를 나타낸다. 아래에서는 원래의 $`J_n`$과 그 합성으로 만든 시험함수를 각각 쓴다.

두 호에서 외부에 노출된 값과 그 반대쪽 값을 순서대로 쓴다.
```math
 (P_0,R_0)=(U\circ w_0,V\circ w_0),\qquad
 (P_\pi,R_\pi)=(V\circ w_\pi,U\circ w_\pi).
```
한 끝만 남기기 위해
```math
 \eta(\zeta)=\frac1{1-i e^\zeta},\qquad
 L_j(x)=\eta(x+ij)P_j(x),\qquad B_j(x)=\eta(x+ij)R_j(x)
```
라 둔다. 닫힌 띠에서 $`|\eta(x+iy)|\le\min(1,e^{-x})`$이고 양쪽 변에서 $`|\eta(x+ij)|^2=1/(1+e^{2x})`$이다. $`P_j(-x)=\overline{P_j(x)}`$이고 $`R_j`$도 같으므로 각 제곱 노름은 정확히 절반으로 줄어든다. 따라서 (3)에 의해
```math
 \sum_{j=0,\pi}(\|L_j\|_2^2+\|B_j\|_2^2)
 =\sin T\int_{-\pi}^\pi (|U|^2+|V|^2)\frac{d\phi}{|D|}
 \asymp N_n^2.                                                       \tag{9}
```
비교 상수는 $`n`$에 무관하다.

먼저 (8)에 $`J_n`$ 자체를 넣는다. $`S_i/S_e`$의 부호와 $`P_\pi,R_\pi`$의 순서를 함께 반영하면
```math
 2\sin T\int_{-\pi}^\pi\overline K_n J_n\,d\phi
 =\sum_{j=0,\pi}\int_{\mathbb R} e^{ip(w_j(x))}
      \overline{P_j(x)}(P_j(x)-R_j(x))\,dx .                       \tag{10}
```
이 식의 실수부에서 대각항은 $`2\cos\gamma\sum_j\|L_j\|_2^2`$ 이상이다. 혼합항의 실수부는 $`x\mapsto-x`$에서 켤레대칭 때문에 짝함수이므로 $`|\eta|^2`$를 곱해 적분한 값의 두 배다. 이 적분에서 $`e^{ip(w_j(x))}`$를 $`\alpha_j`$로 바꾼 오차가 $`o(1)`$임을 보자. $`x<-M`$에서는 위상 차가 $`M\to\infty`$일 때 균일하게 0으로 가고, $`x>M`$에서는 $`|\eta|^2\le e^{-2M}`$이다. 나머지 구간에서 $`R_j\to0`$은 조건 3에 따른다. 세 부분에 코시–슈바르츠 부등식을 적용해 먼저 $`n`$, 다음에 $`M`$을 무한대로 보낸다. 결론은
```math
 \Re\sum_{j=0,\pi}\alpha_j\int_{\mathbb R}
        \overline{L_j}(L_j-B_j)\,dx\ \le o(1).                    \tag{11}
```
이 단계에서 $`P_j`$가 중간 구간에서 강하게 0으로 갈 필요는 없다.

## 5. 고차 영점을 보존하는 이동 시험함수

$`k`$는 (7)의 핵이다. $`(T_k f)(x)=\int_0^\infty k(\tau) f(x+\tau)\,d\tau`$로 정한다. 이번에는 다음 **복소 등식**을 얻는다.
```math
 \sum_{j=0,\pi}\alpha_j\int_{\mathbb R}
      \overline{L_j}\,T_k(L_j-B_j)\,dx=o(1).                       \tag{12}
```

$`\tau>0`$에 대해
```math
 c_\tau=2e^{-\tau}-1,\qquad
 \varphi_\tau(w)=a\,z\,\frac{z+c_\tau}{1+c_\tau z},
 \quad z=\bar a w,\qquad C(w)=\frac{w+a}{2a}
```
라 둔다. $`\varphi_\tau`$는 유한 블라슈케 곱에 절댓값 1인 상수를 곱한 것으로 $`0,a`$를 고정하며 $`\varphi_\tau'(a)=2/(1+c_\tau)=e^\tau`$이다. 원점을 고정하므로 합성은 $`w^nH^2`$를 보존하고 노름도 보존한다. 실제로 $`\varphi_\tau^j`$들은 경계에서 절댓값이 1이고, 지수가 다르면 내적이 양의 거듭제곱의 원주 평균 또는 그 켤레이므로 0이다. 다항식 근사로 일반 $`H^2`$ 함수에도 같은 결론이 성립한다.

따라서 다음 함수는 (8)에 넣을 수 있다.
```math
 J_n^*(w)=C(w)\int_0^\infty k(\tau)e^{\tau/2}
                J_n(\varphi_\tau(w))\,d\tau .                      \tag{13}
```
$`k`$의 지지는 $`(0,\infty)`$ 안의 고정된 유한 닫힌 구간에 들어 있다. 적분은 $`L^2`$의 닫힌 부분공간 $`w^nH^2`$에서 취하며 노름은 $`\|C\|_\infty\|k(\tau)e^{\tau/2}\|_1\|J_n\|_2`$ 이하다. 푸비니로 거의 모든 점에서 점별 적분과 같다. 또 다항식 근사와 위 등거리 성질로 합성의 $`\tau`$에 대한 연속성도 따른다.

**끝점 $`a`$를 벗어난 부분.** 원주에서 $`\partial_\tau\varphi_\tau`$는 $`w=\pm a`$에서만 0이다. 실제로 $`c_\tau`$에 대한 미분은 $`az(1-z^2)/(1+c_\tau z)^2`$이다. 두 점을 피한 닫힌 부분에서 그 절댓값은 $`\tau`$의 고정 구간에 걸쳐 양의 하한을 갖는다. 고정된 $`w\ne\pm a`$에서 $`c_\tau`$에 대한 일차분수식은 단사다. 따라서 $`\tau`$를 $`\varphi_\tau(w)`$의 편각으로 바꾸면 (13)은 유계인 적분핵을 갖는다. 유한 측도 위의 이 연산자는 힐베르트–슈미트 연산자이므로 콤팩트하다. $`J_n\rightharpoonup0`$에서 그 출력은 강하게 0으로 간다. $`-a`$ 근방의 출력 노름은 합성의 등거리 성질에 의해 그 근방의 $`\sup|C|`$에 상수배를 한 값 이하다. $`C(-a)=0`$이므로 이 근방을 줄일 수 있다. 결국 $`a`$의 임의의 고정 근방 바깥에서 $`\|J_n^*\|_2\to0`$이다.

**$`a`$ 근방의 이동.** 충분히 큰 $`M`$과 $`x<-M`$에서
```math
 \varphi_\tau(w_j(x))=w_j(x+\xi_j(x,\tau)),\qquad
 \xi_j(x,\tau)=\tau+O(e^x),\qquad
 \partial_\tau\xi_j(x,\tau)=1+O(e^x).                               \tag{14}
```
두 호에서 같은 부호로 이동한다. 실제로 $`v=e^\zeta=(a-w)/(1-aw)`$가 $`a`$에서의 정칙 좌표이고 $`v=(-1)^{j/\pi}e^x`$다. 이 좌표에서 $`\varphi_\tau`$는 실축을 보존하며 전개는 $`v\mapsto e^\tau v+O(v^2)`$다. $`\tau`$의 콤팩트 구간에서 나머지를 한 번 $`\tau`$로 미분해도 같은 차수이므로 (14)가 따른다. 같은 호에서
```math
 C(w_j(x))\,e^{\tau/2}
       \frac{S_i(w_j(x))}{S_i(w_j(x+\xi_j(x,\tau)))}=1+O(e^x)
```
이다. $`D`$가 $`a`$에서 단순 영점을 가지므로 같은 가지의 제곱근 비는 $`\tau=0`$의 항등사상에서 연속으로 옮기면 양의 부호다.

$`\epsilon_0=1,\ \epsilon_\pi=-1`$이라 하자. 큰 $`M`$에서 $`\partial_\tau\xi_j\ge1/2`$이므로 (13)에서 $`\tau`$ 대신 $`\xi_j(x,\tau)`$로 적분한다. $`k`$의 지지를 내부에 포함하는 구간을 고정하고 바깥으로는 0으로 연장하면, 새 핵과 $`k`$의 차는 고정된 유한 구간 안에서 $`O(e^x)`$다. 이는 (14)의 역함수와 위 제곱근 비, $`k`$의 유계인 일차 미분에 따른다. 따라서
```math
 \left\|\epsilon_j S_i(w_j) J_n^*(w_j)
            -T_k(P_j-R_j)\right\|_{L^2(x<-M)}
         \le C_1 e^{-M}\|P_j-R_j\|_2 .                             \tag{15}
```
실제로 오차의 절댓값은 $`C_2e^{-M}\int_I |(P_j-R_j)(x+y)|\,dy`$ 이하이며 고정 구간 $`I`$에 대해 적분의 삼각부등식을 쓰면 된다. 이 방법은 높은 주파수에서 원래 경곗값의 도함수를 제어할 필요가 없다.

**내적의 극한.** (8)에 이 시험함수를 넣고 (10)과 같은 변수변환을 하면
```math
 2\sin T\int\overline K_n J_n^*\,d\phi
  =\sum_j\int e^{ip(w_j)}\overline{P_j}\,
                   \epsilon_j S_i(w_j)J_n^*(w_j)\,dx=o(1).
```
고정한 $`M`$에 대해 $`x\ge-M`$ 부분은 $`a`$를 벗어난 부분의 추정으로 사라진다. $`x<-M`$에서는 (15)를 쓰고 위상은 $`\alpha_j`$로, $`P_j,R_j`$는 $`L_j,B_j`$로 바꾼다. 이동량이 유계이고 $`\eta=1+O(e^x)`$이므로 이때 오차는 $`M\to\infty`$에서 $`n`$에 균일하게 사라진다.

마지막으로 (12)의 좌변에 해당하는 적분을 실수선 전체로 넓혀도 된다. $`x>M`$에서 $`\|L_j\|_{L^2(x>M)}=O(e^{-M})`$이고 $`\|T_k\|\le\|k\|_1`$이다. 고정 구간 $`[-M,M]`$에서는 $`L_j(x)-B_j(x)=\epsilon_j\eta(x+ij)S_i(w_j(x))J_n(w_j(x))`$가 약하게 0으로 간다. 실제로 $`J_n\mapsto L_j-B_j`$는 (3)에 따라 원주 $`L^2`$에서 실수선 $`L^2`$로의 유계 선형사상이다. 출력을 $`[-M,M]`$으로 제한한 $`T_k`$의 핵 $`k(y-x)`$은 제곱적분 가능하므로 이 구간의 출력이 강하게 0으로 간다. 이로써 (12)가 증명된다.

## 6. 이동식과 푸리에 하한의 적용

띠 위에서 $`\widetilde U=\eta(U\circ\chi)`$, $`\widetilde V=\eta(V\circ\chi)`$라 둔다. $`U\circ\chi,V\circ\chi`$와 이 두 함수는 고정한 $`n`$에서 닫힌 띠 양 끝을 따라 $`O_n(e^{-(A-d)|x|})`$이다. 따라서 각 함수 $`f`$의 수평선 값 $`f_y(x)=f(x+iy)`$에 대해
```math
 \widehat{f_y}(s)=e^{-ys}\widehat{f_0}(s),\qquad 0\le y\le\pi .       \tag{16}
```
$`f(\zeta)e^{-is\zeta}`$를 직사각형 위에서 적분하면 세로변이 사라진다. 경계에서는 먼저 내부의 직사각형을 쓰고 연속성과 위 감쇠로 극한을 취하면 된다. $`e^{-2ys}\le1+e^{-2\pi s}`$와 플랑슈렐 등식에서 각 수평선의 $`L^2`$ 노름이 $`n,y`$에 균일하게 유계다. 닫힌 내부 부분 띠에서 함수와 일차 미분의 일양 상계도 얻는다. 고정된 작은 원판에서 수평선 추정을 적분한 뒤 원판 평균 부등식과 코시 추정을 쓰면 된다.

**가중치를 곱한 이동식.** (5)는 $`L^2(\mathbb R)`$에서 다음을 준다.
```math
 B_0(x)=e^{-A\Delta}\widetilde U(x+\Delta)+o_{L^2}(1),\qquad
 B_\pi(x)=e^{A\Delta}\widetilde V(x+i\pi-\Delta)+o_{L^2}(1).         \tag{17}
```
실제로 $`x\to-\infty`$일 때
```math
 \log D(\chi(\zeta))=\zeta+c_*+O(e^x)
```
이다. 실제로 $`D(\chi(\zeta))=(a^2-1)(a-\bar a)e^\zeta/(1-ae^\zeta)^2`$이고 $`\Im\zeta+T`$가 0과 $`2\pi`$ 사이에 있으므로 닫힌 띠에 균일하게 $`|D|\asymp e^{-|x|}`$이다. $`D(\chi(\zeta))/e^\zeta`$가 $`e^\zeta=0`$에서 정칙이고 0이 아닌 극한을 가지므로 띠 전체에서 같은 로그 상수 $`c_*`$를 쓸 수 있다. 따라서 $`W\circ\chi`$의 이동 전후 비는 첫 식에서 $`e^{-r\Delta}(1+o(1))`$, 둘째 식에서 $`e^{r\Delta}(1+o(1))`$이다. $`e^{h/2}`$의 연속성과 $`\eta\to1`$을 썼으며 이 오차는 $`n`$에 균일하다. (5)의 $`e^{\mp\Delta}`$와 곱하면 (17)의 두 계수가 나온다.

$`x<-M`$에서 변형된 이동량 $`\epsilon_{\pm,n}`$을 0으로 바꾸는 점별 오차는 내부 미분 상계로 $`O(e^x)`$다. 따라서 변형된 선에서도 $`L^2`$ 노름이 유계이고 위의 곱셈 오차는 $`M\to\infty`$에서 균일하게 사라진다. $`E_{\pm,n}`$ 항에는 $`|W(w_j(x))|\le C e^{rx}`$와 조건 4를 쓴다. $`x>M`$에서는 이동한 점을 포함해 $`|\eta|\le e^{u-M}`$이므로 가중치 $`\eta`$를 곱하기 전의 수평선 상계로 제어된다. 남은 고정 구간 $`[-M,M]`$에서는 조건 3으로 오차가 $`o_n(1)`$이다. 먼저 $`n\to\infty`$의 상극한을 취하고 양쪽 꼬리 추정에 $`M\to\infty`$를 쓰면 (17)이 성립한다.

**주파수별 비교.** 거의 모든 $`s`$에서
```math
 (l,b,c,g)=(\widehat L_0,\widehat B_0,\widehat B_\pi,\widehat L_\pi)
```
라 쓰자. (16), (17), 실수 평행이동의 부호에서
```math
 c=tl,\qquad g=tb,\qquad
 b-Ql=o_{L^2}(1),\qquad c-Q^{-1}g=o_{L^2}(1).                       \tag{18}
```
특히 $`Ql,Q^{-1}g`$는 각각 높이 $`\delta,\pi-\delta`$의 수평선 값에서 얻으므로 $`L^2`$에 속한다. 다음 함수로 네 성분을 함께 근사한다.
```math
 \xi(s)=
 \begin{cases}
 l(s)&s\ge0,\\
 g(s)/(tQ)&s<0,
 \end{cases}
 \qquad (l,b,c,g)=(1,Q,t,tQ)\xi+o_{L^2}(1).                         \tag{19}
```
양의 쪽에서는 $`t\le1`$이므로 $`b-Ql`$과 $`t(b-Ql)`$만 남고, 음의 쪽에서는 $`t^{-1}\le1`$이므로 $`c-Q^{-1}g`$와 $`t^{-1}(c-Q^{-1}g)`$만 남는다.

(11)에 (12)의 실수부를 더하고 플랑슈렐 등식을 적용한다. $`I+T_k`$의 승수는 (7)의 $`m`$이다. 따라서
```math
 \Re\int_{\mathbb R} m(s)\left[
 e^{i\gamma}\bar l(l-b)+e^{-i\gamma}\bar g(g-c)\right]ds
 \le o(1).                                                          \tag{20}
```
$`m`$은 유계이고 네 성분의 제곱 노름 합도 유계이므로 (19)로 바꾸는 오차는 코시–슈바르츠 부등식으로 $`o(1)`$이다. 대괄호는 바꾼 뒤
```math
 e^{i\gamma}\left[(1-Q)+e^{-2i\gamma}t^2\bar Q(Q-1)\right]|\xi|^2
 = e^{i\gamma}\mathcal B|\xi|^2
```
이다. 여기서 **오른쪽 호의 상대 위상은 $`e^{-2i\gamma}=e^{2\pi iA}`$** 이다. (7), (19), (9)를 순서대로 쓰면
```math
 o(1)\ \ge\ \varepsilon\int_{\mathbb R}\mathcal M|\xi|^2\,ds
 =\varepsilon\sum_{j=0,\pi}(\|L_j\|_2^2+\|B_j\|_2^2)+o(1).
```
그러므로 $`N_n\to0`$이다. $`\square`$

## 7. 원래 문제에 남는 조건

이 정리는 높은 푸리에 성분과 내부의 극한을 이미 제어한 단계에서 쓴다. [수직 절단선 §2](VerticalCut.md)의 다항식 경로에서는 두 끝의 함수가 같으므로 외부 적분 경로와 겹침의 거리 조건을 생략한다. 그때 필요한 유일성은 [주로그의 리프트](Lift.md)의 분류식으로 확인한다. 아래에는 [기하 부록](../WeldingGeometry.md)의 외부 경로를 그대로 쓸 때의 조건도 적었다.

- **가중 외부 추정.** [기존 외부 경로 추정](../Welding.md)의 끝점 거리 변수를 $`\rho`$라 하자. 끝 근방에서 외부 함수의 절댓값이 $`|w|^n\rho^{1-d}`$의 **$`n`$에 무관한** 상수배 이하이고, 나머지 경로에는 기존의 제곱합 소멸 추정이 성립한다고 따로 가정하면 추가 인자 $`D_e^r`$는 끝점에서 적분의 거듭제곱을 $`\rho^{A-d-1/2}`$로 바꾼다. 따라서 $`n+j`$번째 계수에 대한 끝점 적분의 $`j`$ 의존성은
  ```math
  \int_0^\epsilon \rho^{A-d-1/2}e^{-cj\rho}\,d\rho
       = O((1+j)^{d-A-1/2}).
  ```
  $`j\le1/\epsilon`$이면 $`O(\epsilon^{A-d+1/2})`$를 쓰고 그보다 크면 위의 식을 써서 제곱합이 $`O(\epsilon^{2(A-d)})`$임을 얻는다. 먼저 $`n\to\infty`$, 다음 $`\epsilon\downarrow0`$으로 보낸다. 조건 1의 $`O_n`$만으로 이 균일 상계가 따르지는 않는다. 무한대에서는 $`D_e^r=1+O(1/w)`$라서 최고 차수가 변하지 않는다. (5)의 잔차가 $`o_n(1)e^{(1-d)x}`$로 균일하게 제어되면 가중 잔차도 $`A-d>0`$에 의해 요구한 $`L^2`$ 조건을 만족한다.
- **내부 극한의 유일성.** 조건 3의 증명이 별도로 필요하다. 예를 들어 [양 끝을 채우는 좌표](../WeldingRate.md) $`q_*`$가 내부 부분 띠에서 $`|q_*|\asymp\rho^\sigma`$이고 $`|q_*'/q_*|=O(\rho^{-1})`$라고 하자. $`U/S_i`$의 하디 상계에서 $`|U|\le C\sqrt{|D|/(1-|w|^2)}`$를 얻는다. 내부 부분 띠에서는 $`|D|\asymp1-|w|^2\asymp\rho`$이므로 $`|F|=O(\rho^{-r})`$이다. 따라서 $`(q_*'/q_*)F`$의 크기는 $`O(|q_*|^{-A/\sigma})`$다. 이 양이 뚫린 원판의 단일값 정칙함수로 내려가고 그 상계가 원판 전체에 유효하다면 $`A<\sigma`$에서 로랑 전개의 음의 항이 모두 사라진다. $`\sigma\le d`$이면 (2)와 $`A<\sigma`$를 동시에 만족할 수 없어 이 크기 추정만으로는 단순극도 배제하지 못한다.

따라서 기존 실수 승수의 [공명](../../TetrationEnergy/Single/General/Resonance.lean)은 위의 가중 시험함수 방법으로 피할 수 있다. 일반 밑에서의 수렴 여부를 결정하려면 특히 내부 극한과 접합 기하를 독립적으로 검증해야 한다.
