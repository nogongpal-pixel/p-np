# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  NP 언어 하나가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  모든 다항식 크기의 단조 검사를 상대로 총오차가 1 미만인
  선형 길이의 하강 경로를 단조 NP 언어 하나에서 보이는 조건은
  [NP ⊄ P/poly와 동치](research/proofs/intervals.md)다.
  [1차 종합](research/records/2026-12-30-first-circuit-phase.md)에 반례와 한계를 기록했다.
- **검증**  [공개 정리 271개](verification/README.md)의 의존 선언 1,172개를
  두 빌드에서 두 형식으로 검사했다. 공리는 0개다. [기계 모형의 함의](research/proofs/machine-criterion.md)
  `PathWitness → ¬PeqNP`까지 Lean에서 확인했다. 역방향은 수학적 자체 검토를
  거쳤다. 전제인 `PathWitness`는 증명하지 못했다.
- **막힌 지점**  하강 경로를 실제로 갖는 고정된 NP 언어가 필요하다.
  [단조성 가정의 역할과 덮개 하한](research/proofs/marked-steps.md)을 확인했다.
- **다음 검사**  일반 회로 하한의 증인 길이를 가정하면 같은 무게 층의 표본
  두 개를 번갈아 쓰는 경로가 나오는지 검증한다. 존재를 이중 부정으로부터
  추출하는 단계가 없어야 한다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
