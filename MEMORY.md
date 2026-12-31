# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  하나의 NP 언어가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  [고정 자원 검사의 필요충분조건](research/proofs/window-witness.md)을 증명했다.
  증인 길이를 입력 길이로 고정하고, 검증기 예산 하나에 대해 모든 유한 구간에서
  검사를 통과하는 판정기 예산이 없다는 조건이 목표와 동치다.
  [교차열 하한](research/proofs/crossing-matrices.md)은 $o(n^2)$ 시간 한계를 모두 배제한다.
- **검증**  [10차 재검사](verification/README.md)의 공개 정리 2,054개에 대한
  의존 그래프는 선언 4,969개, 안전한 선언을 모두 포함한 확장 그래프는 5,248개다.
  참조된 공리는 0개다.
- **막힌 지점**  위 조건에 맞는 검증기 예산의 존재는 미해결이다.
  [하나의 증가 P 언어](PNP/PureLimit.lean)도 같은 이차 시간 하한을 만족한다.
- **다음 검사**  기계표와 계산 기록을 읽는 한 고정 언어에 대해 P 소속과
  `PeqNP`의 동치를 양방향으로 검증한다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
