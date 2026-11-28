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
private def box21995_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram139_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_8_gram177_run0 : Option (Grid 12) := box21995_8_gram177_run0Rows.map Grid.ofRows
private theorem box21995_8_gram177_run0_eq : (box21995_8_gram139_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_8_gram177_run0 := by decide +kernel

private theorem box21995_8_gram177_run : box21995_8_gram139_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_8_gram177_run0 :=
  box21995_8_gram177_run0_eq

private def box21995_8_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram177_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box21995_8_gram177_left : Option (Grid 12) := box21995_8_gram177_leftRows.map Grid.ofRows
private theorem box21995_8_gram177_left_eq : splitChild? row21995Orientation.signs box21995_8_gram177_run0 0 0 0 5 (185612445021838) false = box21995_8_gram177_left := by decide +kernel

private def box21995_8_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram177_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box21995_8_gram177_right : Option (Grid 12) := box21995_8_gram177_rightRows.map Grid.ofRows
private theorem box21995_8_gram177_right_eq : splitChild? row21995Orientation.signs box21995_8_gram177_run0 0 0 0 5 (185612445021838) true = box21995_8_gram177_right := by decide +kernel

private def box21995_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram177_left.bind (run row21995Orientation.signs 11 0x21307120321070537032213032107385b05121505310))).map Grid.toRows)
private def box21995_8_gram178_run0 : Option (Grid 12) := box21995_8_gram178_run0Rows.map Grid.ofRows
private theorem box21995_8_gram178_run0_eq : (box21995_8_gram177_left.bind (run row21995Orientation.signs 11 0x21307120321070537032213032107385b05121505310)) = box21995_8_gram178_run0 := by decide +kernel

private theorem box21995_8_gram178_run : box21995_8_gram177_left.bind (run row21995Orientation.signs 11 0x21307120321070537032213032107385b05121505310) = box21995_8_gram178_run0 :=
  box21995_8_gram178_run0_eq

private def box21995_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram178_run0 0 0 1 11 (149337252581278) false).map Grid.toRows)
private def box21995_8_gram178_left : Option (Grid 12) := box21995_8_gram178_leftRows.map Grid.ofRows
private theorem box21995_8_gram178_left_eq : splitChild? row21995Orientation.signs box21995_8_gram178_run0 0 0 1 11 (149337252581278) false = box21995_8_gram178_left := by decide +kernel

private def box21995_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram178_run0 0 0 1 11 (149337252581278) true).map Grid.toRows)
private def box21995_8_gram178_right : Option (Grid 12) := box21995_8_gram178_rightRows.map Grid.ofRows
private theorem box21995_8_gram178_right_eq : splitChild? row21995Orientation.signs box21995_8_gram178_run0 0 0 1 11 (149337252581278) true = box21995_8_gram178_right := by decide +kernel

private def box21995_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram178_left.bind (run row21995Orientation.signs 32 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2b7327491b690b460946074ba97b8b25360b2b732b690b460b720b31060b2b09191b0b690b25360b2b09191b0b690b390b310a1b9b09191b0b25390b1b351b051))).map Grid.toRows)
private def box21995_8_gram179_run0 : Option (Grid 12) := box21995_8_gram179_run0Rows.map Grid.ofRows
private theorem box21995_8_gram179_run0_eq : (box21995_8_gram178_left.bind (run row21995Orientation.signs 32 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2b7327491b690b460946074ba97b8b25360b2b732b690b460b720b31060b2b09191b0b690b25360b2b09191b0b690b390b310a1b9b09191b0b25390b1b351b051)) = box21995_8_gram179_run0 := by decide +kernel

private def box21995_8_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram179_run0.bind (run row21995Orientation.signs 24 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2))).map Grid.toRows)
private def box21995_8_gram179_run32 : Option (Grid 12) := box21995_8_gram179_run32Rows.map Grid.ofRows
private theorem box21995_8_gram179_run32_eq : (box21995_8_gram179_run0.bind (run row21995Orientation.signs 24 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2)) = box21995_8_gram179_run32 := by decide +kernel

private theorem box21995_8_gram179_run : box21995_8_gram178_left.bind (run row21995Orientation.signs 56 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2b7327491b690b460946074ba97b8b25360b2b732b690b460b720b31060b2b09191b0b690b25360b2b09191b0b690b390b310a1b9b09191b0b25390b1b351b051) = box21995_8_gram179_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2b7327491b690b460946074ba97b8b25360b2b732b690b460b720b31060b2b09191b0b690b25360b2b09191b0b690b390b310a1b9b09191b0b25390b1b351b051 box21995_8_gram179_run0_eq (box21995_8_gram179_run32_eq)

private def box21995_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram179_run32 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram179_left : Option (Grid 12) := box21995_8_gram179_leftRows.map Grid.ofRows
private theorem box21995_8_gram179_left_eq : splitChild? row21995Orientation.signs box21995_8_gram179_run32 0 0 0 5 (174862264382303) false = box21995_8_gram179_left := by decide +kernel

private def box21995_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram179_run32 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram179_right : Option (Grid 12) := box21995_8_gram179_rightRows.map Grid.ofRows
private theorem box21995_8_gram179_right_eq : splitChild? row21995Orientation.signs box21995_8_gram179_run32 0 0 0 5 (174862264382303) true = box21995_8_gram179_right := by decide +kernel

private def box21995_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram179_left.bind (run row21995Orientation.signs 24 0xa194a17474919781947191b094608130712074ba7194809360b2b73290b19781b351b251b051b4609460325021505310))).map Grid.toRows)
private def box21995_8_gram180_run0 : Option (Grid 12) := box21995_8_gram180_run0Rows.map Grid.ofRows
private theorem box21995_8_gram180_run0_eq : (box21995_8_gram179_left.bind (run row21995Orientation.signs 24 0xa194a17474919781947191b094608130712074ba7194809360b2b73290b19781b351b251b051b4609460325021505310)) = box21995_8_gram180_run0 := by decide +kernel

private theorem box21995_8_gram180_run : box21995_8_gram179_left.bind (run row21995Orientation.signs 24 0xa194a17474919781947191b094608130712074ba7194809360b2b73290b19781b351b251b051b4609460325021505310) = box21995_8_gram180_run0 :=
  box21995_8_gram180_run0_eq

def box21995_8_gram180 : Tree 12 := .close 24 0xa194a17474919781947191b094608130712074ba7194809360b2b73290b19781b351b251b051b4609460325021505310
private theorem box21995_8_gram180_checked : box21995_8_gram180.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram179_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram180_run (by decide +kernel)

private def box21995_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram179_right.bind (run row21995Orientation.signs 32 0x974171909460974074ba97b8b7a4719498b360b2b732b49174917091409197819471974191b0b46094607120321074ba73857194b25360b2b732b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram181_run0 : Option (Grid 12) := box21995_8_gram181_run0Rows.map Grid.ofRows
private theorem box21995_8_gram181_run0_eq : (box21995_8_gram179_right.bind (run row21995Orientation.signs 32 0x974171909460974074ba97b8b7a4719498b360b2b732b49174917091409197819471974191b0b46094607120321074ba73857194b25360b2b732b351b251b051325021505310)) = box21995_8_gram181_run0 := by decide +kernel

private def box21995_8_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram181_run0.bind (run row21995Orientation.signs 3 0x974171909460))).map Grid.toRows)
private def box21995_8_gram181_run32 : Option (Grid 12) := box21995_8_gram181_run32Rows.map Grid.ofRows
private theorem box21995_8_gram181_run32_eq : (box21995_8_gram181_run0.bind (run row21995Orientation.signs 3 0x974171909460)) = box21995_8_gram181_run32 := by decide +kernel

private theorem box21995_8_gram181_run : box21995_8_gram179_right.bind (run row21995Orientation.signs 35 0x974171909460974074ba97b8b7a4719498b360b2b732b49174917091409197819471974191b0b46094607120321074ba73857194b25360b2b732b351b251b051325021505310) = box21995_8_gram181_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x974171909460974074ba97b8b7a4719498b360b2b732b49174917091409197819471974191b0b46094607120321074ba73857194b25360b2b732b351b251b051325021505310 box21995_8_gram181_run0_eq (box21995_8_gram181_run32_eq)

def box21995_8_gram181 : Tree 12 := .close 35 0x974171909460974074ba97b8b7a4719498b360b2b732b49174917091409197819471974191b0b46094607120321074ba73857194b25360b2b732b351b251b051325021505310
private theorem box21995_8_gram181_checked : box21995_8_gram181.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram179_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram181_run (by decide +kernel)

def box21995_8_gram179 : Tree 12 := .split 56 0x74ba71949781b690b460719460b29781946074ba71949781b690b46074ba719460b29781b690b460946074ba719460b2b7327491b690b460946074ba97b8b25360b2b732b690b460b720b31060b2b09191b0b690b25360b2b09191b0b690b390b310a1b9b09191b0b25390b1b351b051 0 5 (174862264382303) box21995_8_gram180 box21995_8_gram181
private theorem box21995_8_gram179_checked : box21995_8_gram179.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram178_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram179_run box21995_8_gram179_left_eq box21995_8_gram179_right_eq box21995_8_gram180_checked box21995_8_gram181_checked

private def box21995_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram178_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b09191b0))).map Grid.toRows)
private def box21995_8_gram182_run0 : Option (Grid 12) := box21995_8_gram182_run0Rows.map Grid.ofRows
private theorem box21995_8_gram182_run0_eq : (box21995_8_gram178_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b09191b0)) = box21995_8_gram182_run0 := by decide +kernel

private theorem box21995_8_gram182_run : box21995_8_gram178_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b09191b0) = box21995_8_gram182_run0 :=
  box21995_8_gram182_run0_eq

def box21995_8_gram182 : Tree 12 := .close 5 0x10b8809390b1b09191b0
private theorem box21995_8_gram182_checked : box21995_8_gram182.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram178_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram182_run (by decide +kernel)

def box21995_8_gram178 : Tree 12 := .split 11 0x21307120321070537032213032107385b05121505310 1 11 (149337252581278) box21995_8_gram179 box21995_8_gram182
private theorem box21995_8_gram178_checked : box21995_8_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram177_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram178_run box21995_8_gram178_left_eq box21995_8_gram178_right_eq box21995_8_gram179_checked box21995_8_gram182_checked

private def box21995_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram177_right.bind (run row21995Orientation.signs 7 0x3210215332107385215321505310))).map Grid.toRows)
private def box21995_8_gram183_run0 : Option (Grid 12) := box21995_8_gram183_run0Rows.map Grid.ofRows
private theorem box21995_8_gram183_run0_eq : (box21995_8_gram177_right.bind (run row21995Orientation.signs 7 0x3210215332107385215321505310)) = box21995_8_gram183_run0 := by decide +kernel

private theorem box21995_8_gram183_run : box21995_8_gram177_right.bind (run row21995Orientation.signs 7 0x3210215332107385215321505310) = box21995_8_gram183_run0 :=
  box21995_8_gram183_run0_eq

private def box21995_8_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram183_run0 0 0 1 11 (149337252581278) false).map Grid.toRows)
private def box21995_8_gram183_left : Option (Grid 12) := box21995_8_gram183_leftRows.map Grid.ofRows
private theorem box21995_8_gram183_left_eq : splitChild? row21995Orientation.signs box21995_8_gram183_run0 0 0 1 11 (149337252581278) false = box21995_8_gram183_left := by decide +kernel

private def box21995_8_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram183_run0 0 0 1 11 (149337252581278) true).map Grid.toRows)
private def box21995_8_gram183_right : Option (Grid 12) := box21995_8_gram183_rightRows.map Grid.ofRows
private theorem box21995_8_gram183_right_eq : splitChild? row21995Orientation.signs box21995_8_gram183_run0 0 0 1 11 (149337252581278) true = box21995_8_gram183_right := by decide +kernel

private def box21995_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram183_left.bind (run row21995Orientation.signs 7 0x60b2b69060b2b690b253b351b051))).map Grid.toRows)
private def box21995_8_gram184_run0 : Option (Grid 12) := box21995_8_gram184_run0Rows.map Grid.ofRows
private theorem box21995_8_gram184_run0_eq : (box21995_8_gram183_left.bind (run row21995Orientation.signs 7 0x60b2b69060b2b690b253b351b051)) = box21995_8_gram184_run0 := by decide +kernel

private theorem box21995_8_gram184_run : box21995_8_gram183_left.bind (run row21995Orientation.signs 7 0x60b2b69060b2b690b253b351b051) = box21995_8_gram184_run0 :=
  box21995_8_gram184_run0_eq

private def box21995_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram184_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram184_left : Option (Grid 12) := box21995_8_gram184_leftRows.map Grid.ofRows
private theorem box21995_8_gram184_left_eq : splitChild? row21995Orientation.signs box21995_8_gram184_run0 0 0 0 5 (196362625661373) false = box21995_8_gram184_left := by decide +kernel

private def box21995_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram184_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram184_right : Option (Grid 12) := box21995_8_gram184_rightRows.map Grid.ofRows
private theorem box21995_8_gram184_right_eq : splitChild? row21995Orientation.signs box21995_8_gram184_run0 0 0 0 5 (196362625661373) true = box21995_8_gram184_right := by decide +kernel

private def box21995_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram184_left.bind (run row21995Orientation.signs 32 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0b690b460946074baa09760b2a0914091b690b4609460a1b997b87053a0b260b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310))).map Grid.toRows)
private def box21995_8_gram185_run0 : Option (Grid 12) := box21995_8_gram185_run0Rows.map Grid.ofRows
private theorem box21995_8_gram185_run0_eq : (box21995_8_gram184_left.bind (run row21995Orientation.signs 32 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0b690b460946074baa09760b2a0914091b690b4609460a1b997b87053a0b260b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310)) = box21995_8_gram185_run0 := by decide +kernel

private def box21995_8_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram185_run0.bind (run row21995Orientation.signs 16 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0))).map Grid.toRows)
private def box21995_8_gram185_run32 : Option (Grid 12) := box21995_8_gram185_run32Rows.map Grid.ofRows
private theorem box21995_8_gram185_run32_eq : (box21995_8_gram185_run0.bind (run row21995Orientation.signs 16 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0)) = box21995_8_gram185_run32 := by decide +kernel

private theorem box21995_8_gram185_run : box21995_8_gram184_left.bind (run row21995Orientation.signs 48 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0b690b460946074baa09760b2a0914091b690b4609460a1b997b87053a0b260b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310) = box21995_8_gram185_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0b690b460946074baa09760b2a0914091b690b4609460a1b997b87053a0b260b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310 box21995_8_gram185_run0_eq (box21995_8_gram185_run32_eq)

def box21995_8_gram185 : Tree 12 := .close 48 0xa194a17491747491978194719741946074ba97b8b7a4719460b274914091b4a0b690b460946074baa09760b2a0914091b690b4609460a1b997b87053a0b260b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310
private theorem box21995_8_gram185_checked : box21995_8_gram185.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram184_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram185_run (by decide +kernel)

private def box21995_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram184_right.bind (run row21995Orientation.signs 32 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b7203210738598b39083b25321538053705360b27032b351b051b69021505310))).map Grid.toRows)
private def box21995_8_gram186_run0 : Option (Grid 12) := box21995_8_gram186_run0Rows.map Grid.ofRows
private theorem box21995_8_gram186_run0_eq : (box21995_8_gram184_right.bind (run row21995Orientation.signs 32 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b7203210738598b39083b25321538053705360b27032b351b051b69021505310)) = box21995_8_gram186_run0 := by decide +kernel

private def box21995_8_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram186_run0.bind (run row21995Orientation.signs 17 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2))).map Grid.toRows)
private def box21995_8_gram186_run32 : Option (Grid 12) := box21995_8_gram186_run32Rows.map Grid.ofRows
private theorem box21995_8_gram186_run32_eq : (box21995_8_gram186_run0.bind (run row21995Orientation.signs 17 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2)) = box21995_8_gram186_run32 := by decide +kernel

private theorem box21995_8_gram186_run : box21995_8_gram184_right.bind (run row21995Orientation.signs 49 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b7203210738598b39083b25321538053705360b27032b351b051b69021505310) = box21995_8_gram186_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b7203210738598b39083b25321538053705360b27032b351b051b69021505310 box21995_8_gram186_run0_eq (box21995_8_gram186_run32_eq)

def box21995_8_gram186 : Tree 12 := .close 49 0x914040a994a7a09797a4709474914091978197419460712074ba71947094215360b2b7324091b690b4609460321074ba97b8215360b2b732409191b0b690b4909460b7203210738598b39083b25321538053705360b27032b351b051b69021505310
private theorem box21995_8_gram186_checked : box21995_8_gram186.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram184_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram186_run (by decide +kernel)

def box21995_8_gram184 : Tree 12 := .split 7 0x60b2b69060b2b690b253b351b051 0 5 (196362625661373) box21995_8_gram185 box21995_8_gram186
private theorem box21995_8_gram184_checked : box21995_8_gram184.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram183_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram184_run box21995_8_gram184_left_eq box21995_8_gram184_right_eq box21995_8_gram185_checked box21995_8_gram186_checked

private def box21995_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram183_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_8_gram187_run0 : Option (Grid 12) := box21995_8_gram187_run0Rows.map Grid.ofRows
private theorem box21995_8_gram187_run0_eq : (box21995_8_gram183_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_8_gram187_run0 := by decide +kernel

private theorem box21995_8_gram187_run : box21995_8_gram183_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_8_gram187_run0 :=
  box21995_8_gram187_run0_eq

def box21995_8_gram187 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_8_gram187_checked : box21995_8_gram187.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram183_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram187_run (by decide +kernel)

def box21995_8_gram183 : Tree 12 := .split 7 0x3210215332107385215321505310 1 11 (149337252581278) box21995_8_gram184 box21995_8_gram187
private theorem box21995_8_gram183_checked : box21995_8_gram183.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram177_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram183_run box21995_8_gram183_left_eq box21995_8_gram183_right_eq box21995_8_gram184_checked box21995_8_gram187_checked

def box21995_8_gram177 : Tree 12 := .split 1 0x98b1 0 5 (185612445021838) box21995_8_gram178 box21995_8_gram183
theorem box21995_8_gram177_checked : box21995_8_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram177_run box21995_8_gram177_left_eq box21995_8_gram177_right_eq box21995_8_gram178_checked box21995_8_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
