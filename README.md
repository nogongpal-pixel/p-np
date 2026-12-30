# P 대 NP 연구 노트

검증하기 쉬운 모든 결정 문제가 결정론적 다항시간에도 풀리는지 묻는
[P 대 NP 문제](https://www.claymath.org/millennium/p-vs-np/)를 연구합니다.
여기서는 **P ≠ NP** 방향의 하한을 시도합니다.

**[현재 결론과 다음 단계](MEMORY.md)** · [연구 기록](research/INDEX.md) ·
[스킬 설치와 검증](harness/README.md) · [작업 규칙](AGENTS.md)

## 읽는 법

P와 NP는 입력 길이 전체에 걸쳐 하나의 기계가 작동하는 균일 모형입니다.
크기 제한이 있는 회로에서는 길이마다 다른 회로를 허용합니다.
NP 언어 하나에 대해 모든 다항식 크기의 일반 회로를 배제하면
P ≠ NP가 따라옵니다. 단조 회로나 NOT 게이트가 제한된 회로에
대한 하한은 적용 범위를 따로 확인해야 합니다.

## 재현

Python 3.11 이상과 Git을 사용합니다. Lean은 `lean-toolchain`에 고정했습니다.
새 컴퓨터에서는 아래 설치 단계를 한 번 실행하세요. 설치된 프로젝트에서는
두 번째 줄부터 실행하면 됩니다.

```sh
python tools/skills.py restore
python tools/skills.py check
python -B .agents/skills/research-state/scripts/research_state.py --root . check --summary
python -B .agents/skills/research-state/scripts/research_state.py --root . handoff --goal P_NE_NP --check
```

원장 검사는 증거 파일의 변경과 의존 관계를 확인합니다.
수학적 결론을 평가할 때는 해당 증명, 가정, 검증 범위도 함께 읽어 주세요.
