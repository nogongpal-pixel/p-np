# 이 프로젝트의 Codex 스킬

설치 위치는 저장소 안의 `.agents/skills`입니다. 다른 프로젝트와 사용자 전역
설정은 그대로 둡니다. [버전 목록](skills.lock.json)에 원본 Git 커밋과 스킬별
파일 해시를 고정했습니다.

| 원본 | 수 | 설치 기준 |
| --- | ---: | --- |
| [Mathbox](https://github.com/nidrissi/mathbox/tree/8dc346d45f559e8aa9f051c5f97bb0bcab28c6fd/skills) | 11 | 전체 `skills/` |
| [Lean](https://github.com/leanprover/skills/tree/7d3da0282e7b724b07620e45cf212f2e05e19334/skills) | 9 | 전체 `skills/` |
| [ECC](https://github.com/affaan-m/ECC/tree/e6e43109fa6c1226ccdfa479bb968d3fa311b21e/skills) | 332 | 기본 329개와 다른 경로의 고유 이름 3개 |

ECC의 번역과 플랫폼별 사본은 같은 폴더 이름마다 하나만 선택했습니다.
기본 경로 밖에서 추가한 것은 `.agents/skills/ecc-conventions`,
`pi/core/skills/ecc-council`, 번역 예제인
`docs/zh-TW/skills/project-guidelines-example`입니다. 마지막 항목은 일본어판과
이름이 같아 한 사본만 선택했습니다. Lean의 `lean-setup` 폴더는 원본이
선언한 `lean4-setup`으로 표시됩니다.

## 복원과 확인

```sh
python tools/skills.py restore
python tools/skills.py check
python tools/skills.py list
```

`restore`는 Codex의 `skill-installer`를 호출합니다. 기본 경로는
`$CODEX_HOME/skills/.system/skill-installer/scripts/install-skill-from-github.py`이고,
`CODEX_HOME`의 기본값은 `~/.codex`입니다. 다른 위치에서는 `--installer`로 지정합니다.
누락된 스킬만 내려받고 기존 버전이 달라졌다면 그 파일을 보존하고 중단합니다.
내려받은 스킬의 스크립트, 훅, MCP 서버, 외부 서비스 의존성은 자동 실행하거나
설정하지 않습니다. 개별 스킬의 사용에는 별도 프로그램이나 권한이 필요할 수 있습니다.

`check`는 네트워크 없이 각 폴더에서 정렬된 상대경로와 파일 내용의 SHA-256을
차례로 해시합니다. Python 바이트코드 캐시만 제외합니다.
정상이라면 11/11, 9/9, 332/332가 표시됩니다. 설치는 다음 턴부터 적용됩니다.
`AGENTS.md`의 순서에 따라 관련 스킬을 골라 씁니다. 같은 이름의 전역 스킬이 있으면
이 연구의 재현에는 프로젝트 경로를 명시합니다.
