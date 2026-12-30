# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  NP 언어 하나가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  단조 NP 언어 하나에 대해 `Long ↔ Escapes ↔ Repeated`와
  `¬Small ↔ NoBlocker`를 [구성적으로 증명](research/proofs/constructive-converse.md)했다.
  후자의 길이 존재 명제에는 이중 부정이 붙는다. 두 버전 모두
  [기계 모형의 분리](research/proofs/machine-criterion.md)에 충분하다.
- **검증**  [5차 공개 정리 389개](verification/README.md)의 의존 선언 1,403개를
  두 빌드에서 두 형식으로 검사했다. 공리는 0개다. `Init` 격리 빌드에서
  프로젝트가 추가한 선언 1,042개도 전수 검사했다.
- **막힌 지점**  이러한 조건을 만족하는 고정된 NP 언어의 존재가 미해결이다.
  [한 번의 비교](research/records/2026-12-30-constructive-converse.md)로는
  단조 검사 하한까지만 얻는다.
- **다음 검사**  임의의 NP 언어를 실제 한 테이프 검증기로 단조화하고,
  새 언어에 대한 일반 회로가 원래 언어의 회로를 주는지 검증한다.
  [수학적 동치](research/proofs/intervals.md)의 형식화에서 남은 부분이다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
