module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram140_left.bind (run row21995Orientation.signs 8 0x21303210213032107385703221505310))).map Grid.toRows)
private def box21995_8_gram141_run0 : Option (Grid 12) := box21995_8_gram141_run0Rows.map Grid.ofRows
private theorem box21995_8_gram141_run0_eq : (box21995_8_gram140_left.bind (run row21995Orientation.signs 8 0x21303210213032107385703221505310)) = box21995_8_gram141_run0 := by decide +kernel

private theorem box21995_8_gram141_run : box21995_8_gram140_left.bind (run row21995Orientation.signs 8 0x21303210213032107385703221505310) = box21995_8_gram141_run0 :=
  box21995_8_gram141_run0_eq

private def box21995_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram141_run0 0 0 1 11 (126227031093426) false).map Grid.toRows)
private def box21995_8_gram141_left : Option (Grid 12) := box21995_8_gram141_leftRows.map Grid.ofRows
private theorem box21995_8_gram141_left_eq : splitChild? row21995Orientation.signs box21995_8_gram141_run0 0 0 1 11 (126227031093426) false = box21995_8_gram141_left := by decide +kernel

private def box21995_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram141_run0 0 0 1 11 (126227031093426) true).map Grid.toRows)
private def box21995_8_gram141_right : Option (Grid 12) := box21995_8_gram141_rightRows.map Grid.ofRows
private theorem box21995_8_gram141_right_eq : splitChild? row21995Orientation.signs box21995_8_gram141_run0 0 0 1 11 (126227031093426) true = box21995_8_gram141_right := by decide +kernel

private theorem box21995_8_gram142_run : box21995_8_gram141_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram141_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram141_left

private def box21995_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram141_left 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram142_left : Option (Grid 12) := box21995_8_gram142_leftRows.map Grid.ofRows
private theorem box21995_8_gram142_left_eq : splitChild? row21995Orientation.signs box21995_8_gram141_left 0 0 0 5 (174862264382303) false = box21995_8_gram142_left := by decide +kernel

private def box21995_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram141_left 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram142_right : Option (Grid 12) := box21995_8_gram142_rightRows.map Grid.ofRows
private theorem box21995_8_gram142_right_eq : splitChild? row21995Orientation.signs box21995_8_gram141_left 0 0 0 5 (174862264382303) true = box21995_8_gram142_right := by decide +kernel

private def box21995_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram142_left.bind (run row21995Orientation.signs 32 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b4602130712092103210a1b997b8738598b363b261b2a0b260b2b73275327132b251b32191b061b0b69021308410321073858153805370537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram143_run0 : Option (Grid 12) := box21995_8_gram143_run0Rows.map Grid.ofRows
private theorem box21995_8_gram143_run0_eq : (box21995_8_gram142_left.bind (run row21995Orientation.signs 32 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b4602130712092103210a1b997b8738598b363b261b2a0b260b2b73275327132b251b32191b061b0b69021308410321073858153805370537532b351b251b051325021505310)) = box21995_8_gram143_run0 := by decide +kernel

private def box21995_8_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram143_run0.bind (run row21995Orientation.signs 32 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b46021307120))).map Grid.toRows)
private def box21995_8_gram143_run32 : Option (Grid 12) := box21995_8_gram143_run32Rows.map Grid.ofRows
private theorem box21995_8_gram143_run32_eq : (box21995_8_gram143_run0.bind (run row21995Orientation.signs 32 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b46021307120)) = box21995_8_gram143_run32 := by decide +kernel

private def box21995_8_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram143_run32.bind (run row21995Orientation.signs 32 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b73275328691))).map Grid.toRows)
private def box21995_8_gram143_run64 : Option (Grid 12) := box21995_8_gram143_run64Rows.map Grid.ofRows
private theorem box21995_8_gram143_run64_eq : (box21995_8_gram143_run32.bind (run row21995Orientation.signs 32 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b73275328691)) = box21995_8_gram143_run64 := by decide +kernel

private def box21995_8_gram143_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram143_run64.bind (run row21995Orientation.signs 15 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a097))).map Grid.toRows)
private def box21995_8_gram143_run96 : Option (Grid 12) := box21995_8_gram143_run96Rows.map Grid.ofRows
private theorem box21995_8_gram143_run96_eq : (box21995_8_gram143_run64.bind (run row21995Orientation.signs 15 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a097)) = box21995_8_gram143_run96 := by decide +kernel

private theorem box21995_8_gram143_run : box21995_8_gram142_left.bind (run row21995Orientation.signs 111 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b4602130712092103210a1b997b8738598b363b261b2a0b260b2b73275327132b251b32191b061b0b69021308410321073858153805370537532b351b251b051325021505310) = box21995_8_gram143_run96 :=
  run_from_eq row21995Orientation.signs 32 79 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b4602130712092103210a1b997b8738598b363b261b2a0b260b2b73275327132b251b32191b061b0b69021308410321073858153805370537532b351b251b051325021505310 box21995_8_gram143_run0_eq (run_from_eq row21995Orientation.signs 32 47 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b46021307120 box21995_8_gram143_run32_eq (run_from_eq row21995Orientation.signs 32 15 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b73275328691 box21995_8_gram143_run64_eq (box21995_8_gram143_run96_eq)))

def box21995_8_gram143 : Tree 12 := .close 111 0x917676a461a4a1747462764242b176919781a6b0b4a074ba71baa197a0974296b7a471946184a164a06461b260b2b73284917491978194719741b341a6b0b4a0b690b460946074baa097a0877385847543757194845360b2b732753286919781947154714351b2519741b321b690b460946021307120321074ba738598b3869360b2b7327532713254b1a8917491a0919781b251b321b690b4602130712092103210a1b997b8738598b363b261b2a0b260b2b73275327132b251b32191b061b0b69021308410321073858153805370537532b351b251b051325021505310
private theorem box21995_8_gram143_checked : box21995_8_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram142_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram143_run (by decide +kernel)

private def box21995_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram142_right.bind (run row21995Orientation.signs 5 0x71203210705321505310))).map Grid.toRows)
private def box21995_8_gram144_run0 : Option (Grid 12) := box21995_8_gram144_run0Rows.map Grid.ofRows
private theorem box21995_8_gram144_run0_eq : (box21995_8_gram142_right.bind (run row21995Orientation.signs 5 0x71203210705321505310)) = box21995_8_gram144_run0 := by decide +kernel

private theorem box21995_8_gram144_run : box21995_8_gram142_right.bind (run row21995Orientation.signs 5 0x71203210705321505310) = box21995_8_gram144_run0 :=
  box21995_8_gram144_run0_eq

private def box21995_8_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram144_run0 0 0 1 11 (120449475721463) false).map Grid.toRows)
private def box21995_8_gram144_left : Option (Grid 12) := box21995_8_gram144_leftRows.map Grid.ofRows
private theorem box21995_8_gram144_left_eq : splitChild? row21995Orientation.signs box21995_8_gram144_run0 0 0 1 11 (120449475721463) false = box21995_8_gram144_left := by decide +kernel

private def box21995_8_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram144_run0 0 0 1 11 (120449475721463) true).map Grid.toRows)
private def box21995_8_gram144_right : Option (Grid 12) := box21995_8_gram144_rightRows.map Grid.ofRows
private theorem box21995_8_gram144_right_eq : splitChild? row21995Orientation.signs box21995_8_gram144_run0 0 0 1 11 (120449475721463) true = box21995_8_gram144_right := by decide +kernel

private def box21995_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram144_left.bind (run row21995Orientation.signs 11 0x73857532738575327385753273857532b460b690b051))).map Grid.toRows)
private def box21995_8_gram145_run0 : Option (Grid 12) := box21995_8_gram145_run0Rows.map Grid.ofRows
private theorem box21995_8_gram145_run0_eq : (box21995_8_gram144_left.bind (run row21995Orientation.signs 11 0x73857532738575327385753273857532b460b690b051)) = box21995_8_gram145_run0 := by decide +kernel

private theorem box21995_8_gram145_run : box21995_8_gram144_left.bind (run row21995Orientation.signs 11 0x73857532738575327385753273857532b460b690b051) = box21995_8_gram145_run0 :=
  box21995_8_gram145_run0_eq

private def box21995_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram145_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram145_left : Option (Grid 12) := box21995_8_gram145_leftRows.map Grid.ofRows
private theorem box21995_8_gram145_left_eq : splitChild? row21995Orientation.signs box21995_8_gram145_run0 0 0 0 5 (180237354702070) false = box21995_8_gram145_left := by decide +kernel

private def box21995_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram145_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram145_right : Option (Grid 12) := box21995_8_gram145_rightRows.map Grid.ofRows
private theorem box21995_8_gram145_right_eq : splitChild? row21995Orientation.signs box21995_8_gram145_run0 0 0 0 5 (180237354702070) true = box21995_8_gram145_right := by decide +kernel

private def box21995_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram145_left.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719460b2b732749140919781947191b0b690b46094607120321074ba97b8738598b3815360b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram146_run0 : Option (Grid 12) := box21995_8_gram146_run0Rows.map Grid.ofRows
private theorem box21995_8_gram146_run0_eq : (box21995_8_gram145_left.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719460b2b732749140919781947191b0b690b46094607120321074ba97b8738598b3815360b2b73275327132b351b251b051325021505310)) = box21995_8_gram146_run0 := by decide +kernel

private def box21995_8_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram146_run0.bind (run row21995Orientation.signs 1 0x9741))).map Grid.toRows)
private def box21995_8_gram146_run32 : Option (Grid 12) := box21995_8_gram146_run32Rows.map Grid.ofRows
private theorem box21995_8_gram146_run32_eq : (box21995_8_gram146_run0.bind (run row21995Orientation.signs 1 0x9741)) = box21995_8_gram146_run32 := by decide +kernel

private theorem box21995_8_gram146_run : box21995_8_gram145_left.bind (run row21995Orientation.signs 33 0x9741946074ba97b8b7a4719460b2b732749140919781947191b0b690b46094607120321074ba97b8738598b3815360b2b73275327132b351b251b051325021505310) = box21995_8_gram146_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x9741946074ba97b8b7a4719460b2b732749140919781947191b0b690b46094607120321074ba97b8738598b3815360b2b73275327132b351b251b051325021505310 box21995_8_gram146_run0_eq (box21995_8_gram146_run32_eq)

def box21995_8_gram146 : Tree 12 := .close 33 0x9741946074ba97b8b7a4719460b2b732749140919781947191b0b690b46094607120321074ba97b8738598b3815360b2b73275327132b351b251b051325021505310
private theorem box21995_8_gram146_checked : box21995_8_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram145_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram146_run (by decide +kernel)

private def box21995_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram145_right.bind (run row21995Orientation.signs 32 0x9074906440b197819871b4719471b7419741b460946074ba97b8719460b2b7327491978191b0b690b4609460b7207120321074ba97b8738598b360b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram147_run0 : Option (Grid 12) := box21995_8_gram147_run0Rows.map Grid.ofRows
private theorem box21995_8_gram147_run0_eq : (box21995_8_gram145_right.bind (run row21995Orientation.signs 32 0x9074906440b197819871b4719471b7419741b460946074ba97b8719460b2b7327491978191b0b690b4609460b7207120321074ba97b8738598b360b2b73275327132b351b251b051325021505310)) = box21995_8_gram147_run0 := by decide +kernel

private def box21995_8_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram147_run0.bind (run row21995Orientation.signs 7 0x9074906440b197819871b4719471))).map Grid.toRows)
private def box21995_8_gram147_run32 : Option (Grid 12) := box21995_8_gram147_run32Rows.map Grid.ofRows
private theorem box21995_8_gram147_run32_eq : (box21995_8_gram147_run0.bind (run row21995Orientation.signs 7 0x9074906440b197819871b4719471)) = box21995_8_gram147_run32 := by decide +kernel

private theorem box21995_8_gram147_run : box21995_8_gram145_right.bind (run row21995Orientation.signs 39 0x9074906440b197819871b4719471b7419741b460946074ba97b8719460b2b7327491978191b0b690b4609460b7207120321074ba97b8738598b360b2b73275327132b351b251b051325021505310) = box21995_8_gram147_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x9074906440b197819871b4719471b7419741b460946074ba97b8719460b2b7327491978191b0b690b4609460b7207120321074ba97b8738598b360b2b73275327132b351b251b051325021505310 box21995_8_gram147_run0_eq (box21995_8_gram147_run32_eq)

def box21995_8_gram147 : Tree 12 := .close 39 0x9074906440b197819871b4719471b7419741b460946074ba97b8719460b2b7327491978191b0b690b4609460b7207120321074ba97b8738598b360b2b73275327132b351b251b051325021505310
private theorem box21995_8_gram147_checked : box21995_8_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram145_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram147_run (by decide +kernel)

def box21995_8_gram145 : Tree 12 := .split 11 0x73857532738575327385753273857532b460b690b051 0 5 (180237354702070) box21995_8_gram146 box21995_8_gram147
private theorem box21995_8_gram145_checked : box21995_8_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram144_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram145_run box21995_8_gram145_left_eq box21995_8_gram145_right_eq box21995_8_gram146_checked box21995_8_gram147_checked

private def box21995_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram144_right.bind (run row21995Orientation.signs 32 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba7385719460b2b7327532b690b460946074ba97b87385a0b260b2b7327532b690b460738598b3b25360b2753291b0b690b720b3107385b2537153b351b251b051))).map Grid.toRows)
private def box21995_8_gram148_run0 : Option (Grid 12) := box21995_8_gram148_run0Rows.map Grid.ofRows
private theorem box21995_8_gram148_run0_eq : (box21995_8_gram144_right.bind (run row21995Orientation.signs 32 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba7385719460b2b7327532b690b460946074ba97b87385a0b260b2b7327532b690b460738598b3b25360b2753291b0b690b720b3107385b2537153b351b251b051)) = box21995_8_gram148_run0 := by decide +kernel

private def box21995_8_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram148_run0.bind (run row21995Orientation.signs 32 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba))).map Grid.toRows)
private def box21995_8_gram148_run32 : Option (Grid 12) := box21995_8_gram148_run32Rows.map Grid.ofRows
private theorem box21995_8_gram148_run32_eq : (box21995_8_gram148_run0.bind (run row21995Orientation.signs 32 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba)) = box21995_8_gram148_run32 := by decide +kernel

private def box21995_8_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram148_run32.bind (run row21995Orientation.signs 32 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b0))).map Grid.toRows)
private def box21995_8_gram148_run64 : Option (Grid 12) := box21995_8_gram148_run64Rows.map Grid.ofRows
private theorem box21995_8_gram148_run64_eq : (box21995_8_gram148_run32.bind (run row21995Orientation.signs 32 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b0)) = box21995_8_gram148_run64 := by decide +kernel

private def box21995_8_gram148_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram148_run64.bind (run row21995Orientation.signs 1 0xa764))).map Grid.toRows)
private def box21995_8_gram148_run96 : Option (Grid 12) := box21995_8_gram148_run96Rows.map Grid.ofRows
private theorem box21995_8_gram148_run96_eq : (box21995_8_gram148_run64.bind (run row21995Orientation.signs 1 0xa764)) = box21995_8_gram148_run96 := by decide +kernel

private theorem box21995_8_gram148_run : box21995_8_gram144_right.bind (run row21995Orientation.signs 97 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba7385719460b2b7327532b690b460946074ba97b87385a0b260b2b7327532b690b460738598b3b25360b2753291b0b690b720b3107385b2537153b351b251b051) = box21995_8_gram148_run96 :=
  run_from_eq row21995Orientation.signs 32 65 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba7385719460b2b7327532b690b460946074ba97b87385a0b260b2b7327532b690b460738598b3b25360b2753291b0b690b720b3107385b2537153b351b251b051 box21995_8_gram148_run0_eq (run_from_eq row21995Orientation.signs 32 33 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba box21995_8_gram148_run32_eq (run_from_eq row21995Orientation.signs 32 1 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b0 box21995_8_gram148_run64_eq (box21995_8_gram148_run96_eq)))

def box21995_8_gram148 : Tree 12 := .close 97 0xa7647462764242b17691978198719761a6b061b0b4a074ba71ba97b8a197a0974296a1b4a0b4b7a461a4a0649283b2537642b73242b17491978182719741b341a6b094b0a1b0b4a0b69074baa197a09773857194b7327532a091978194719741b460946074baa19773854375719460b2b732753254b197819741b690b460946074ba7385719460b2b7327532b690b460946074ba97b87385a0b260b2b7327532b690b460738598b3b25360b2753291b0b690b720b3107385b2537153b351b251b051
private theorem box21995_8_gram148_checked : box21995_8_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram144_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram148_run (by decide +kernel)

def box21995_8_gram144 : Tree 12 := .split 5 0x71203210705321505310 1 11 (120449475721463) box21995_8_gram145 box21995_8_gram148
private theorem box21995_8_gram144_checked : box21995_8_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram142_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram144_run box21995_8_gram144_left_eq box21995_8_gram144_right_eq box21995_8_gram145_checked box21995_8_gram148_checked

def box21995_8_gram142 : Tree 12 := .split 0 0x0 0 5 (174862264382303) box21995_8_gram143 box21995_8_gram144
private theorem box21995_8_gram142_checked : box21995_8_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram141_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram142_run box21995_8_gram142_left_eq box21995_8_gram142_right_eq box21995_8_gram143_checked box21995_8_gram144_checked

private def box21995_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram141_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_8_gram149_run0 : Option (Grid 12) := box21995_8_gram149_run0Rows.map Grid.ofRows
private theorem box21995_8_gram149_run0_eq : (box21995_8_gram141_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_8_gram149_run0 := by decide +kernel

private theorem box21995_8_gram149_run : box21995_8_gram141_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_8_gram149_run0 :=
  box21995_8_gram149_run0_eq

private def box21995_8_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram149_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram149_left : Option (Grid 12) := box21995_8_gram149_leftRows.map Grid.ofRows
private theorem box21995_8_gram149_left_eq : splitChild? row21995Orientation.signs box21995_8_gram149_run0 0 0 0 5 (174862264382303) false = box21995_8_gram149_left := by decide +kernel

private def box21995_8_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram149_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram149_right : Option (Grid 12) := box21995_8_gram149_rightRows.map Grid.ofRows
private theorem box21995_8_gram149_right_eq : splitChild? row21995Orientation.signs box21995_8_gram149_run0 0 0 0 5 (174862264382303) true = box21995_8_gram149_right := by decide +kernel

private def box21995_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram149_left.bind (run row21995Orientation.signs 32 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba97b8a087b25360b2b7327132a891a091b251b32191b0b690b4909460213071203210738598b3b25380537053a0b260b2753290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram150_run0 : Option (Grid 12) := box21995_8_gram150_run0Rows.map Grid.ofRows
private theorem box21995_8_gram150_run0_eq : (box21995_8_gram149_left.bind (run row21995Orientation.signs 32 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba97b8a087b25360b2b7327132a891a091b251b32191b0b690b4909460213071203210738598b3b25380537053a0b260b2753290b1b351b251b051325021505310)) = box21995_8_gram150_run0 := by decide +kernel

private def box21995_8_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram150_run0.bind (run row21995Orientation.signs 15 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba))).map Grid.toRows)
private def box21995_8_gram150_run32 : Option (Grid 12) := box21995_8_gram150_run32Rows.map Grid.ofRows
private theorem box21995_8_gram150_run32_eq : (box21995_8_gram150_run0.bind (run row21995Orientation.signs 15 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba)) = box21995_8_gram150_run32 := by decide +kernel

private theorem box21995_8_gram150_run : box21995_8_gram149_left.bind (run row21995Orientation.signs 47 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba97b8a087b25360b2b7327132a891a091b251b32191b0b690b4909460213071203210738598b3b25380537053a0b260b2753290b1b351b251b051325021505310) = box21995_8_gram150_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba97b8a087b25360b2b7327132a891a091b251b32191b0b690b4909460213071203210738598b3b25380537053a0b260b2753290b1b351b251b051325021505310 box21995_8_gram150_run0_eq (box21995_8_gram150_run32_eq)

def box21995_8_gram150 : Tree 12 := .close 47 0xb4a0b46040baa097a094a06460b2409197819741a6b0b690b460946074ba97b8a087b25360b2b7327132a891a091b251b32191b0b690b4909460213071203210738598b3b25380537053a0b260b2753290b1b351b251b051325021505310
private theorem box21995_8_gram150_checked : box21995_8_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram149_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram150_run (by decide +kernel)

private def box21995_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram149_right.bind (run row21995Orientation.signs 32 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba97b8738560b2b7327532a891a091b6906190b4607385a0b260b27532713291b0b69071203210738598b3b25382538053705360b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram151_run0 : Option (Grid 12) := box21995_8_gram151_run0Rows.map Grid.ofRows
private theorem box21995_8_gram151_run0_eq : (box21995_8_gram149_right.bind (run row21995Orientation.signs 32 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba97b8738560b2b7327532a891a091b6906190b4607385a0b260b27532713291b0b69071203210738598b3b25382538053705360b2b351b251b051325021505310)) = box21995_8_gram151_run0 := by decide +kernel

private def box21995_8_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram151_run0.bind (run row21995Orientation.signs 32 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba))).map Grid.toRows)
private def box21995_8_gram151_run32 : Option (Grid 12) := box21995_8_gram151_run32Rows.map Grid.ofRows
private theorem box21995_8_gram151_run32_eq : (box21995_8_gram151_run0.bind (run row21995Orientation.signs 32 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba)) = box21995_8_gram151_run32 := by decide +kernel

private def box21995_8_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram151_run32.bind (run row21995Orientation.signs 3 0x219661a4a174))).map Grid.toRows)
private def box21995_8_gram151_run64 : Option (Grid 12) := box21995_8_gram151_run64Rows.map Grid.ofRows
private theorem box21995_8_gram151_run64_eq : (box21995_8_gram151_run32.bind (run row21995Orientation.signs 3 0x219661a4a174)) = box21995_8_gram151_run64 := by decide +kernel

private theorem box21995_8_gram151_run : box21995_8_gram149_right.bind (run row21995Orientation.signs 67 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba97b8738560b2b7327532a891a091b6906190b4607385a0b260b27532713291b0b69071203210738598b3b25382538053705360b2b351b251b051325021505310) = box21995_8_gram151_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba97b8738560b2b7327532a891a091b6906190b4607385a0b260b27532713291b0b69071203210738598b3b25382538053705360b2b351b251b051325021505310 box21995_8_gram151_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba box21995_8_gram151_run32_eq (box21995_8_gram151_run64_eq))

def box21995_8_gram151 : Tree 12 := .close 67 0x219661a4a174a16492837491978182719741a6b074baa197a0977194a094a064b732978194719741a6b0b69074baa097a087738571947053b732753297819741b460946074ba97b8738560b2b7327532a891a091b6906190b4607385a0b260b27532713291b0b69071203210738598b3b25382538053705360b2b351b251b051325021505310
private theorem box21995_8_gram151_checked : box21995_8_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram149_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram151_run (by decide +kernel)

def box21995_8_gram149 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (174862264382303) box21995_8_gram150 box21995_8_gram151
private theorem box21995_8_gram149_checked : box21995_8_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram141_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram149_run box21995_8_gram149_left_eq box21995_8_gram149_right_eq box21995_8_gram150_checked box21995_8_gram151_checked

def box21995_8_gram141 : Tree 12 := .split 8 0x21303210213032107385703221505310 1 11 (126227031093426) box21995_8_gram142 box21995_8_gram149
theorem box21995_8_gram141_checked : box21995_8_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram140_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram141_run box21995_8_gram141_left_eq box21995_8_gram141_right_eq box21995_8_gram142_checked box21995_8_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
