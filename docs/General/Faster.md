# 실수 고정점에서 더 빠른 수렴률

[기본 증명](RealFixed.md) · [밑에 공통인 상한](UniformBase.md) · [실수 높이의 복원](Recovery.md) · [증명 범위](../WeldingIntervals.md)

[기본 증명](RealFixed.md)의 기호를 쓴다. 고정된 $`a,M,m`$에서 허용 함수 $`g_k`$가 $`E_k(g_k)\le M E_k(G_k)`$를 만족하면 다음 상계가 성립한다.
```math
 \boxed{\displaystyle
 \|g_k-H\|_{C^m[0,1]}\le C_{a,M,m}
 \begin{cases}
     k^{-1/2}(p/q)^k,&1<a<e^{1/e},\\
     e^{-c\sqrt k},&a=e^{1/e}.
 \end{cases}}                                                     \tag{1}
```
여기서 $`c>0`$은 절대상수로 잡을 수 있고 부등식은 충분히 큰 $`k`$에 대한 것이다. [복원 정리](Recovery.md)에 의해 실수 높이 $`(-2,\infty)`$ 전체에서 각 고정 차수 도함수에도 같은 상한이 성립한다. 기본 상한 $`O(k(p/q)^k)`$, $`O(1/k)`$은 각각 [기하급수 정리](../../TetrationEnergy/Single/RealFixed/Geometric/Conclusion.lean)와 [실수 고정점 정리](../../TetrationEnergy/Single/RealFixed/Conclusion.lean)에서 Lean으로 검증했다. 이 글의 개선은 수기 증명이다. 최적 속도는 주장하지 않는다.

## 1. 유한 방정식과 무한 방정식의 차이

$`u(z)=H(pz)=1+\sum_{j\ge1}D_j z^j/w_j`$로 놓고 $`T_k=\sum_{j>k}|D_j|`$라 하자. [기본 증명 §3](RealFixed.md)에 의해 $`\sum j|D_j|<\infty`$이고 $`u(F)=F'u`$이다. 이 등식의 테일러 계수를 비교하면 기본 증명의 식 (4)에서 모든 양의 차수를 쓰는 식을 얻는다. 실제로 $`F`$가 열린 원판을 그 안으로 보내므로 원점 주위에서 항별 계산할 수 있다.

$`v_j=d_{k,j}-D_j`$ ($`1\le j\le k`$), $`v_0=0`$으로 두면
```math
 v_i=\sum_{j=1}^k M_{ij}v_j+e_i,\quad
 e_i=-\sum_{j>k}M_{ij}D_j\quad(0\le i<k),\qquad
 \sum_{i<k}|e_i|\le T_k .
```
$`\lambda_j=\Pr(X_j\ge k)`$로 놓자. 부호를 유지해 합하면
```math
 (1-\lambda_k)v_k=\sum_{j<k,\ j\ge1}\lambda_jv_j-\sum_{i<k}e_i .
```
이 식의 절댓값에 $`k`$를 곱한 것과 양의 차수의 식의 절댓값에 $`i`$를 곱한 것을 더하면
```math
 \sum_{j=1}^k (j-\mathbb E\min(X_j,k))|v_j|
       \le \sum_{i<k}i|e_i|+k\left|\sum_{i<k}e_i\right|\le 2kT_k.   \tag{2}
```
각 괄호는 1 이상이다. 또 $`\mu<1`$이면
$`k-\mathbb E X_k=k-\mu(k-1)-\eta_k\ge (1-\mu)(k-1)`$이다. 따라서 $`k\ge2`$에서
```math
 |v_k|\le
 \begin{cases} 4T_k/(1-\mu),&\mu<1,\\ 2kT_k,&\mu=1.\end{cases}       \tag{3}
```
낮은 차수에는 [기본 증명 식 (9)](RealFixed.md)를 쓴다. 마지막 열을 우변으로 옮기면 $`\sum_{1\le j<k}|v_j|/(j+1)^2\le T_k+|v_k|`$이다. $`j=k`$의 차와 $`j>k`$의 꼬리는 따로 더한다. 고정된 $`1/p<r<1`$에서 $`\sup_j(j+1)^2 r^j<\infty`$이므로 $`|z|\le r`$에서의 값부터 코시 공식으로
```math
       \|P_k-H\|_{C^m[0,1]}\le C_{a,m}(T_k+|v_k|).                   \tag{4}
```

실제 허용 함수로 옮길 때 [기본 증명 식 (10)](RealFixed.md)의 $`p-t`$를 그대로 두고 코시–슈바르츠를 쓴다. $`h=g_k^{(k)}/k!`$에 대해
```math
 \begin{aligned}
  \sum_{i<k} w_i |[z^i]R|
   &\le \frac{k}{L} w_k p\int_0^1(p-t)^{k-1}|h(t)|\,dt\\
   &\le \frac{k w_k p^{k+1/2}}{L\sqrt{2k-1}}\|h\|_2
    \le C_{a,M}\sqrt{k}\,|d_{k,k}|.
 \end{aligned}
```
$`\int_0^1(p-t)^{2k-2}\,dt\le p^{2k-1}/(2k-1)`$을 사용했다. $`k\ge m+2`$에서 지운 마지막 열과 $`k`$차 항을 더하고, 실제 적분 나머지에는 $`k^{m+1}p^{-k}=O_{a,m}(1)`$을 쓰면
```math
 \|g_k-H\|_{C^m[0,1]}
   \le C_{a,M,m}\{T_k+|v_k|+\sqrt k(|D_k|+|v_k|)\}.               \tag{5}
```
이제 극한 함수의 계수만 추정하면 된다.

## 2. 고정점이 둘인 경우

$`s=q/p>1,\ F(s)=s,\ \lambda=F'(s)=\mu s>1`$이다. $`u`$는 $`|z|<s`$에서 정칙이다. $`|F(z)|<s`$이므로 이 원판 전체에서 $`u(F)=F'u`$이다. 닫힌 원판의 점 중 $`s`$를 제외하면 $`\Re z<s`$이고, $`u(F(z))/F'(z)`$가 이 반평면 전체에서 같은 정칙 연장을 준다.

여기서는 국소 선형화 없이 공변식 자체를 쓴다. $`F''=\mu F'`$이므로 한 번, 두 번, 세 번 미분하면
```math
 \begin{aligned}
 u'&=u'\circ F-\mu u,\\
 u''&=F'(u''\circ F)-\mu u',\\
 u'''&=(F')^2(u'''\circ F)+\mu^2u'.
 \end{aligned}
```
마지막 식에서는 $`F''(u''\circ F)=\mu(u''+\mu u')`$여서 $`u''`$가 사라진다.

$`z_i=F^{\circ i}(z),\ r_i=|s-z_i|`$라 하자. $`1<b<\lambda`$를 고른다. $`r_i<\delta`$이면 $`r_{i+1}\ge b r_i`$가 되도록 $`\delta>0`$을 작게 잡는다. $`0<r_0<\delta`$에서 시작해 처음 $`r_n\ge\delta`$가 될 때 멈춘다. $`r_n\le2s`$이고 $`\sum_{i<n}r_i\le b\delta/(b-1)`$이다. 테일러 전개로
```math
 \frac{|F'(z_i)|r_i}{r_{i+1}}=1+O_a(r_i).
```
$`\delta`$를 충분히 작게 잡으면 각 비의 로그 절댓값이 $`C r_i`$ 이하다. 따라서 임의의 $`0\le i\le j\le n`$에서
```math
 |(F^{\circ(j-i)})'(z_i)|\asymp_a r_j/r_i .
```
마지막 점은 콤팩트 집합 $`\{|z|\le s,\ |s-z|\ge\delta\}`$에 속한다. 이 집합은 $`\Re z<s`$ 안에 있으므로 $`u,u',u'''`$가 유계다. $`u(z_n)=(F^{\circ(n-i)})'(z_i)u(z_i)`$에서 $`|u(z_i)|\le C r_i`$, 첫 미분식에서 $`|u'(z_i)|\le C`$를 얻는다. 셋째 식을 반복하면
```math
 |u'''(z)|\le C\left((r_n/r_0)^2+\sum_{i<n}(r_i/r_0)^2\right)
       \le C_a |s-z|^{-2}.
```
이 부등식은 $`r_0\ge\delta`$인 곳에서도 콤팩트성으로 성립한다. $`j\ge3,\ r=s(1-1/j)`$로 두고 $`u'''`$의 $`j-3`$차 계수에 코시 적분을 적용한다. $`(2\pi)^{-1}\int_0^{2\pi}|s-re^{it}|^{-2}\,dt=1/(s^2-r^2)=O_a(j)`$이므로
```math
       |[z^j]u|\le \frac{C_a r^{-j+3}j}{j(j-1)(j-2)}
            =O_a(s^{-j}j^{-2}).
```
$`w_j=O_a(j)`$에서 $`|D_k|+T_k=O_a(s^{-k}/k)`$를 얻는다. (3), (5)가 첫째 상계를 준다.

## 3. 임계 밑의 부채꼴에서 얻는 곱

이제 $`\mu=1,\ w_j=1,\ F(z)=e^{z-1}`$이다. $`w=1-z,\ \phi(w)=1-e^{-w}`$로 둔다. 작은 $`w`$에서
```math
 R(w)=2\log\frac{\sinh(w/2)}{w/2}
```
는 $`R(0)=R'(0)=0`$으로 정칙이다. 이 절의 $`R`$은 §1의 적분 나머지와 별개다. $`w_n=\phi^n(w)`$라 쓰자. 어떤 작은 $`\varepsilon>0`$과 $`C`$에 대해
```math
 0<|w|<\varepsilon,\quad |\arg w|<3\pi/4
 \ \Longrightarrow\qquad
 |w_n|\le C |w|/(1+n|w|) .                                         \tag{6}
```
실제로 $`v=1/w`$에서 반복은 $`v\mapsto v+1/2+O(1/|v|)`$이다. $`c_0=\tfrac12\cos(3\pi/8)>0`$이면 $`|v+n/2|\ge (|v|+n/2)\cos(\arg v/2)\ge c_0(|v|+n)`$이다. $`R_0>2`$를 $`|v|\ge R_0`$에서 이동 오차가 $`c_0/2`$ 이하가 되도록 택하고 $`0<\varepsilon<c_0/(2R_0)`$으로 잡는다. 이때 $`|v_j|\ge(c_0/2)(|v|+j)`$라는 귀납 가정 아래 각 이동 오차가 $`c_0/2`$ 이하다. $`n`$걸음의 오차가 $`nc_0/2`$ 이하이므로 귀납이 닫힌다. $`C=2/c_0`$이며 모든 $`|w_j|\le1/R_0`$여서 로그를 원점의 가지로 읽을 수 있다.

따라서 $`A(w)=\sum_{n\ge0} R(w_n)`$는 이 부채꼴에서 정칙이고 $`A=O(|w|)`$이다. [기본 증명 식 (11)](RealFixed.md)에 의해 $`0<w<\varepsilon`$에서
```math
         u(1-w)=B(0)^{-1} w^2 \exp A(w).                              \tag{7}
```
두 영역의 교집합 $`0<|w|<\varepsilon,\ |1-w|<1`$은 두 원판의 교집합이고 $`\Re w>0`$에 포함되므로 연결되어 있다. 따라서 (7)이 정칙 연장을 준다. $`z=1`$을 제외한 나머지 닫힌 단위원판에는 $`u(F(z))/F'(z)`$로 연장한다.

## 4. 임계 밑의 계수 추정

각 $`N\ge1`$에 대해 $`A_N=\sum_{j=1}^N a_j w^j`$를
```math
           R(w)-A_N(w)+A_N(\phi(w))=O(w^{N+2})
```
로 정한다. $`\phi(w)=w-w^2/2+O(w^3)`$이므로 $`w^j-\phi(w)^j=(j/2)w^{j+1}+O(w^{j+2})`$여서 계수가 순서대로 정해진다. 상수 $`D`$를 충분히 크게 고르면
```math
                         |a_j|\le D^j j!.                            \tag{8}
```
이를 보이려면 $`h(w)=\phi(w)/w,\ h(0)=1`$로 두자. 단위원판에서 $`|h|\le 1+K|w|`$이므로 반지름 $`1/j`$에서 $`|h^j|\le e^K`$이다. 따라서 코시 공식으로 $`|[w^l]\,(1-h^j)|\le (Cj)^l`$ ($`l\ge1`$)이다. $`C\ge1`$을 늘려 $`|[w^l]R|\le C^l`$도 만족시킨다. 계수 재귀식은
```math
 |a_i|\le \frac2i\left(C^{i+1}
             +\sum_{1\le j<i} |a_j|(Cj)^{i+1-j}\right).
```
귀납 가정을 쓰고 $`D^i i!`$로 나누면 $`j!\,j^{i-j}\le i!,\ j/i\le1`$에서 우변은 $`2C(C/D)^i+2C\sum_{l\ge1}(C/D)^l`$ 이하다. 이를 1보다 작게 잡으면 (8)이 성립한다.

$`0<\rho<\min(1/2,1/(4D))`$를 잡는다. $`|w|\le\rho/N`$에서 $`|\phi(w)|\le 2\rho/N`$이고 $`2D\rho<1/2`$이면 (8)과 $`j!\le N^j`$로 $`A_N(w),A_N(\phi(w))`$가 $`N`$에 균일하게 유계다. 따라서 $`E_N=R-A_N+A_N\circ\phi`$는 이 원판에서 유계이고 원점에 $`N+2`$차 이상의 영점이 있어
```math
               |E_N(w)|\le C_1 (N|w|/\rho)^{N+2}.
```
(6)의 부채꼴에서 $`|w|\le c_1/N`$이면 $`0<c_1<\min(\varepsilon,\rho/C,\rho/2)`$로 택해 모든 $`w_n`$에 이를 적용한다. $`A_N(w_n)\to A_N(0)=0`$이므로 $`A-A_N=\sum_{n\ge0}E_N(w_n)`$이다. 이 망원합과 $`\sum_{n\ge0}(1+n|w|)^{-N-2}\le1+1/|w|`$로
```math
 |A(w)-A_N(w)|\le C_2 (C_3 N)^{N+2}|w|^{N+1}
                       \le C_4 (C_5 N|w|)^N.                      \tag{9}
```
상수는 $`N,w`$와 무관하다. 마지막 부등식에서는 $`N^2|w|\le c_1 N`$을 상수의 $`N`$제곱에 흡수했다. $`A,A_N`$가 이 범위에서 유계이므로 (9)를 지수함수에 옮길 수 있다. $`B(0)^{-1}w^2\exp A_N(w)`$는 반지름 $`\rho/N`$에서 균일하게 유계이므로 그 $`N-1`$차 테일러 다항식 $`Q_{N-1}`$에 대해, $`N|w|/\rho\le1/2`$인 기하급수 꼬리를 합쳐
```math
          |u(1-w)-Q_{N-1}(w)|\le C_6(C_7 N |w|)^N                  \tag{10}
```
을 얻는다.

$`|z|<1`$에서 $`0<|w|=|1-z|\le\varepsilon/2,\ w=1-z`$이면 $`|\arg w|<\pi/2`$이다. 중심 $`w`$, 반지름 $`|w|/4`$인 원판이 (6)의 부채꼴 안에 들어간다. $`|w|\le c_1/(2N)`$이면 (10)에서 $`Q_{N-1}`$을 빼고 코시 미분 공식을 쓴다. $`|w|>c_1/(2N)`$이면 같은 원 위에서 (7)의 균일한 상계만으로 충분하다. $`|1-z|\ge\varepsilon/2,\ |z|\le1`$인 콤팩트 집합은 $`\Re z<1`$에 들어가므로 고정 근방에서 정칙이다. 세 추정을 합하면
```math
          \sup_{|z|<1}|u^{(N)}(z)|\le C_8 N!(C_9 N)^N .
```
$`1\le N\le j/2`$에서 $`u^{(N)}`$의 $`j-N`$차 계수에 단위원판의 코시 추정을 쓰면
```math
 |D_j|\le C_8(2C_9 N^2/j)^N .
```
$`N=\lfloor c_2\sqrt j\rfloor,\ 2C_9 c_2^2<1`$로 정하면 $`j\ge\max(c_2^{-2},4c_2^2)`$에서 이 범위에 든다. 유한 개 예외는 상수에 넣어 $`|D_j|\le C_{10}e^{-c_3\sqrt j}`$이다. 적분 비교로 $`T_k\le C_{10}(2\sqrt k/c_3+2/c_3^2)e^{-c_3\sqrt k}`$이다. (3), (5)의 $`O(k^2)`$ 인자를 흡수하도록 $`0<c<c_3`$를 택하면 (1)의 둘째 상계가 따른다. $`\square`$
