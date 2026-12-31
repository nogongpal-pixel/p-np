# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  하나의 NP 언어가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  [기록 질문의 대각선 논증](research/proofs/trace-hardness.md)으로 등식 아래
  단일 지수시간의 한 언어에 대한 충분히 큰 모든 길이에서의 지수 회로 하한을 보였다.
  [한 검증기](research/proofs/witness-length-code.md)에서 폭만 달리하면 모든 NP 언어가 나온다.
- **검증**  [13차 재검사](verification/README.md)의 공개 정리 4,149개에 대한
  의존 그래프는 각각 8,846개 선언, 모든 안전한 선언을 포함한 확장 그래프는
  9,304개 선언이다. 참조한 공리는 0개다.
- **막힌 지점**  등식에서 얻은 어려운 언어는 그 가정 아래 NP 밖에 있다.
  [국소 거부 표](research/proofs/local-invariants.md)가 없는 특정 구현은
  공집합에도 존재한다. 모든 구현을 동시에 다룰 조건이 필요하다.
- **다음 검사**  등식이 모든 길이에서 회로 크기가 최대인 언어의 존재까지 강제하는지,
  최대에 한 번이라도 못 미치는 길이로 분리를 보일 수 있는지 확인한다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
