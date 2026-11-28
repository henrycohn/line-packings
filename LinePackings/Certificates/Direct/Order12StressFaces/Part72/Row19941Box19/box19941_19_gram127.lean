module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram115_right.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_19_gram127_run0 : Option (Grid 12) := box19941_19_gram127_run0Rows.map Grid.ofRows
private theorem box19941_19_gram127_run0_eq : (box19941_19_gram115_right.bind (run row19941Orientation.signs 1 0xb341)) = box19941_19_gram127_run0 := by decide +kernel

private theorem box19941_19_gram127_run : box19941_19_gram115_right.bind (run row19941Orientation.signs 1 0xb341) = box19941_19_gram127_run0 :=
  box19941_19_gram127_run0_eq

private def box19941_19_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram127_run0 0 0 3 11 (-128973364901238) false).map Grid.toRows)
private def box19941_19_gram127_left : Option (Grid 12) := box19941_19_gram127_leftRows.map Grid.ofRows
private theorem box19941_19_gram127_left_eq : splitChild? row19941Orientation.signs box19941_19_gram127_run0 0 0 3 11 (-128973364901238) false = box19941_19_gram127_left := by decide +kernel

private def box19941_19_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram127_run0 0 0 3 11 (-128973364901238) true).map Grid.toRows)
private def box19941_19_gram127_right : Option (Grid 12) := box19941_19_gram127_rightRows.map Grid.ofRows
private theorem box19941_19_gram127_right_eq : splitChild? row19941Orientation.signs box19941_19_gram127_run0 0 0 3 11 (-128973364901238) true = box19941_19_gram127_right := by decide +kernel

private def box19941_19_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram127_left.bind (run row19941Orientation.signs 32 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120b6a7a67487b381b37183b0738073605243b150b1b341403164b043b0b6a7a67487b381b370b3b0737081b341403174ba93b887b381b364b143b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram128_run0 : Option (Grid 12) := box19941_19_gram128_run0Rows.map Grid.ofRows
private theorem box19941_19_gram128_run0_eq : (box19941_19_gram127_left.bind (run row19941Orientation.signs 32 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120b6a7a67487b381b37183b0738073605243b150b1b341403164b043b0b6a7a67487b381b370b3b0737081b341403174ba93b887b381b364b143b1b671b731b031)) = box19941_19_gram128_run0 := by decide +kernel

private def box19941_19_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram128_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120))).map Grid.toRows)
private def box19941_19_gram128_run32 : Option (Grid 12) := box19941_19_gram128_run32Rows.map Grid.ofRows
private theorem box19941_19_gram128_run32_eq : (box19941_19_gram128_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120)) = box19941_19_gram128_run32 := by decide +kernel

private def box19941_19_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram128_run32.bind (run row19941Orientation.signs 28 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a7))).map Grid.toRows)
private def box19941_19_gram128_run64 : Option (Grid 12) := box19941_19_gram128_run64Rows.map Grid.ofRows
private theorem box19941_19_gram128_run64_eq : (box19941_19_gram128_run32.bind (run row19941Orientation.signs 28 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a7)) = box19941_19_gram128_run64 := by decide +kernel

private theorem box19941_19_gram128_run : box19941_19_gram127_left.bind (run row19941Orientation.signs 92 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120b6a7a67487b381b37183b0738073605243b150b1b341403164b043b0b6a7a67487b381b370b3b0737081b341403174ba93b887b381b364b143b1b671b731b031) = box19941_19_gram128_run64 :=
  run_from_eq row19941Orientation.signs 32 60 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120b6a7a67487b381b37183b0738073605243b150b1b341403164b043b0b6a7a67487b381b370b3b0737081b341403174ba93b887b381b364b143b1b671b731b031 box19941_19_gram128_run0_eq (run_from_eq row19941Orientation.signs 32 28 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120 box19941_19_gram128_run32_eq (box19941_19_gram128_run64_eq))

def box19941_19_gram128 : Tree 12 := .close 92 0x9130931093b891b49062605292b19081b980b940b26560b4917481b38173b07380739062b67192719761b34190317031403143b06120b6a761b460b4a6749174718350b19781b671403164b043b06120b6a760b49184a67487b381b371838173b0736052653250b1b671b341403184b064b043b063206120b6a7a67487b381b37183b0738073605243b150b1b341403164b043b0b6a7a67487b381b370b3b0737081b341403174ba93b887b381b364b143b1b671b731b031
private theorem box19941_19_gram128_checked : box19941_19_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram128_run (by decide +kernel)

private def box19941_19_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram127_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_19_gram129_run0 : Option (Grid 12) := box19941_19_gram129_run0Rows.map Grid.ofRows
private theorem box19941_19_gram129_run0_eq : (box19941_19_gram127_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_19_gram129_run0 := by decide +kernel

private theorem box19941_19_gram129_run : box19941_19_gram127_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_19_gram129_run0 :=
  box19941_19_gram129_run0_eq

private def box19941_19_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram129_run0 0 0 1 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram129_left : Option (Grid 12) := box19941_19_gram129_leftRows.map Grid.ofRows
private theorem box19941_19_gram129_left_eq : splitChild? row19941Orientation.signs box19941_19_gram129_run0 0 0 1 11 (81242858479228) false = box19941_19_gram129_left := by decide +kernel

private def box19941_19_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram129_run0 0 0 1 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram129_right : Option (Grid 12) := box19941_19_gram129_rightRows.map Grid.ofRows
private theorem box19941_19_gram129_right_eq : splitChild? row19941Orientation.signs box19941_19_gram129_run0 0 0 1 11 (81242858479228) true = box19941_19_gram129_right := by decide +kernel

private def box19941_19_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram129_left.bind (run row19941Orientation.signs 21 0x61526052653250b16320b0736052653250b14351632070b3b073b652605254b170b150b1b251b051b731))).map Grid.toRows)
private def box19941_19_gram130_run0 : Option (Grid 12) := box19941_19_gram130_run0Rows.map Grid.ofRows
private theorem box19941_19_gram130_run0_eq : (box19941_19_gram129_left.bind (run row19941Orientation.signs 21 0x61526052653250b16320b0736052653250b14351632070b3b073b652605254b170b150b1b251b051b731)) = box19941_19_gram130_run0 := by decide +kernel

private theorem box19941_19_gram130_run : box19941_19_gram129_left.bind (run row19941Orientation.signs 21 0x61526052653250b16320b0736052653250b14351632070b3b073b652605254b170b150b1b251b051b731) = box19941_19_gram130_run0 :=
  box19941_19_gram130_run0_eq

private def box19941_19_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram130_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram130_left : Option (Grid 12) := box19941_19_gram130_leftRows.map Grid.ofRows
private theorem box19941_19_gram130_left_eq : splitChild? row19941Orientation.signs box19941_19_gram130_run0 0 0 4 11 (58290243255844) false = box19941_19_gram130_left := by decide +kernel

private def box19941_19_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram130_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram130_right : Option (Grid 12) := box19941_19_gram130_rightRows.map Grid.ofRows
private theorem box19941_19_gram130_right_eq : splitChild? row19941Orientation.signs box19941_19_gram130_run0 0 0 4 11 (58290243255844) true = box19941_19_gram130_right := by decide +kernel

private def box19941_19_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram130_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4869464b0b680b6a7869464b1a6306120b6a761b460b464b1b671a341a6306120b6a760b4a65364b1b6714351a051a341703184b075ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_19_gram131_run0 : Option (Grid 12) := box19941_19_gram131_run0Rows.map Grid.ofRows
private theorem box19941_19_gram131_run0_eq : (box19941_19_gram130_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4869464b0b680b6a7869464b1a6306120b6a761b460b464b1b671a341a6306120b6a760b4a65364b1b6714351a051a341703184b075ba71baa5b4a1b454b140b1)) = box19941_19_gram131_run0 := by decide +kernel

private def box19941_19_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram131_run0.bind (run row19941Orientation.signs 32 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4))).map Grid.toRows)
private def box19941_19_gram131_run32 : Option (Grid 12) := box19941_19_gram131_run32Rows.map Grid.ofRows
private theorem box19941_19_gram131_run32_eq : (box19941_19_gram131_run0.bind (run row19941Orientation.signs 32 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4)) = box19941_19_gram131_run32 := by decide +kernel

private def box19941_19_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram131_run32.bind (run row19941Orientation.signs 26 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b4))).map Grid.toRows)
private def box19941_19_gram131_run64 : Option (Grid 12) := box19941_19_gram131_run64Rows.map Grid.ofRows
private theorem box19941_19_gram131_run64_eq : (box19941_19_gram131_run32.bind (run row19941Orientation.signs 26 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b4)) = box19941_19_gram131_run64 := by decide +kernel

private theorem box19941_19_gram131_run : box19941_19_gram130_left.bind (run row19941Orientation.signs 90 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4869464b0b680b6a7869464b1a6306120b6a761b460b464b1b671a341a6306120b6a760b4a65364b1b6714351a051a341703184b075ba71baa5b4a1b454b140b1) = box19941_19_gram131_run64 :=
  run_from_eq row19941Orientation.signs 32 58 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4869464b0b680b6a7869464b1a6306120b6a761b460b464b1b671a341a6306120b6a760b4a65364b1b6714351a051a341703184b075ba71baa5b4a1b454b140b1 box19941_19_gram131_run0_eq (run_from_eq row19941Orientation.signs 32 26 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4 box19941_19_gram131_run32_eq (box19941_19_gram131_run64_eq))

private def box19941_19_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram131_run64 0 0 3 11 (-122322573107772) false).map Grid.toRows)
private def box19941_19_gram131_left : Option (Grid 12) := box19941_19_gram131_leftRows.map Grid.ofRows
private theorem box19941_19_gram131_left_eq : splitChild? row19941Orientation.signs box19941_19_gram131_run64 0 0 3 11 (-122322573107772) false = box19941_19_gram131_left := by decide +kernel

private def box19941_19_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram131_run64 0 0 3 11 (-122322573107772) true).map Grid.toRows)
private def box19941_19_gram131_right : Option (Grid 12) := box19941_19_gram131_rightRows.map Grid.ofRows
private theorem box19941_19_gram131_right_eq : splitChild? row19941Orientation.signs box19941_19_gram131_run64 0 0 3 11 (-122322573107772) true = box19941_19_gram131_right := by decide +kernel

private def box19941_19_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram131_left.bind (run row19941Orientation.signs 29 0x80949062927197617261618061b460b4869491846052978184b064b0b680869491848173807350b140b184b064b087b381b380b3b073b671b731))).map Grid.toRows)
private def box19941_19_gram132_run0 : Option (Grid 12) := box19941_19_gram132_run0Rows.map Grid.ofRows
private theorem box19941_19_gram132_run0_eq : (box19941_19_gram131_left.bind (run row19941Orientation.signs 29 0x80949062927197617261618061b460b4869491846052978184b064b0b680869491848173807350b140b184b064b087b381b380b3b073b671b731)) = box19941_19_gram132_run0 := by decide +kernel

private theorem box19941_19_gram132_run : box19941_19_gram131_left.bind (run row19941Orientation.signs 29 0x80949062927197617261618061b460b4869491846052978184b064b0b680869491848173807350b140b184b064b087b381b380b3b073b671b731) = box19941_19_gram132_run0 :=
  box19941_19_gram132_run0_eq

def box19941_19_gram132 : Tree 12 := .close 29 0x80949062927197617261618061b460b4869491846052978184b064b0b680869491848173807350b140b184b064b087b381b380b3b073b671b731
private theorem box19941_19_gram132_checked : box19941_19_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram132_run (by decide +kernel)

private def box19941_19_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram131_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052653284b064b0b680a6306320b6a760b4869481738073605264b150b140b184b0b680a6306120b6a761b4a0b460b4869487b381b380b3b07364b1b680a6306120))).map Grid.toRows)
private def box19941_19_gram133_run0 : Option (Grid 12) := box19941_19_gram133_run0Rows.map Grid.ofRows
private theorem box19941_19_gram133_run0_eq : (box19941_19_gram131_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052653284b064b0b680a6306320b6a760b4869481738073605264b150b140b184b0b680a6306120b6a761b4a0b460b4869487b381b380b3b07364b1b680a6306120)) = box19941_19_gram133_run0 := by decide +kernel

private def box19941_19_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram133_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052))).map Grid.toRows)
private def box19941_19_gram133_run32 : Option (Grid 12) := box19941_19_gram133_run32Rows.map Grid.ofRows
private theorem box19941_19_gram133_run32_eq : (box19941_19_gram133_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052)) = box19941_19_gram133_run32 := by decide +kernel

private def box19941_19_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram133_run32.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_19_gram133_run64 : Option (Grid 12) := box19941_19_gram133_run64Rows.map Grid.ofRows
private theorem box19941_19_gram133_run64_eq : (box19941_19_gram133_run32.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_19_gram133_run64 := by decide +kernel

private theorem box19941_19_gram133_run : box19941_19_gram131_right.bind (run row19941Orientation.signs 66 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052653284b064b0b680a6306320b6a760b4869481738073605264b150b140b184b0b680a6306120b6a761b4a0b460b4869487b381b380b3b07364b1b680a6306120) = box19941_19_gram133_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052653284b064b0b680a6306320b6a760b4869481738073605264b150b140b184b0b680a6306120b6a761b4a0b460b4869487b381b380b3b07364b1b680a6306120 box19941_19_gram133_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052 box19941_19_gram133_run32_eq (box19941_19_gram133_run64_eq))

def box19941_19_gram133 : Tree 12 := .close 66 0x8094906292719761613061b460b49184b65460526532b05184b064b063b0b680637560b48694b05480b3506260529781b05164b0b6806520b6a760b48694918450626052653284b064b0b680a6306320b6a760b4869481738073605264b150b140b184b0b680a6306120b6a761b4a0b460b4869487b381b380b3b07364b1b680a6306120
private theorem box19941_19_gram133_checked : box19941_19_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram133_run (by decide +kernel)

def box19941_19_gram131 : Tree 12 := .split 90 0xb6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a6306120b6a761b460b4869464b1b680a630612061b460b4869464b0b680b6a7869464b1a6306120b6a761b460b464b1b671a341a6306120b6a760b4a65364b1b6714351a051a341703184b075ba71baa5b4a1b454b140b1 3 11 (-122322573107772) box19941_19_gram132 box19941_19_gram133
private theorem box19941_19_gram131_checked : box19941_19_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram131_run box19941_19_gram131_left_eq box19941_19_gram131_right_eq box19941_19_gram132_checked box19941_19_gram133_checked

private def box19941_19_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram130_right.bind (run row19941Orientation.signs 32 0xb6a1b671a67161a7a67561b4b654a6536152653275b164b1b7a1b6a1b671b7416370a630612074bab6a7a375637561b4a0b460b4a65375b164b1b671a051b741a341703175ba74ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_19_gram134_run0 : Option (Grid 12) := box19941_19_gram134_run0Rows.map Grid.ofRows
private theorem box19941_19_gram134_run0_eq : (box19941_19_gram130_right.bind (run row19941Orientation.signs 32 0xb6a1b671a67161a7a67561b4b654a6536152653275b164b1b7a1b6a1b671b7416370a630612074bab6a7a375637561b4a0b460b4a65375b164b1b671a051b741a341703175ba74ba71baa5b4a1b454b140b1)) = box19941_19_gram134_run0 := by decide +kernel

private def box19941_19_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram134_run0.bind (run row19941Orientation.signs 9 0xb6a1b671a67161a7a67561b4b654a6536152))).map Grid.toRows)
private def box19941_19_gram134_run32 : Option (Grid 12) := box19941_19_gram134_run32Rows.map Grid.ofRows
private theorem box19941_19_gram134_run32_eq : (box19941_19_gram134_run0.bind (run row19941Orientation.signs 9 0xb6a1b671a67161a7a67561b4b654a6536152)) = box19941_19_gram134_run32 := by decide +kernel

private theorem box19941_19_gram134_run : box19941_19_gram130_right.bind (run row19941Orientation.signs 41 0xb6a1b671a67161a7a67561b4b654a6536152653275b164b1b7a1b6a1b671b7416370a630612074bab6a7a375637561b4a0b460b4a65375b164b1b671a051b741a341703175ba74ba71baa5b4a1b454b140b1) = box19941_19_gram134_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb6a1b671a67161a7a67561b4b654a6536152653275b164b1b7a1b6a1b671b7416370a630612074bab6a7a375637561b4a0b460b4a65375b164b1b671a051b741a341703175ba74ba71baa5b4a1b454b140b1 box19941_19_gram134_run0_eq (box19941_19_gram134_run32_eq)

def box19941_19_gram134 : Tree 12 := .close 41 0xb6a1b671a67161a7a67561b4b654a6536152653275b164b1b7a1b6a1b671b7416370a630612074bab6a7a375637561b4a0b460b4a65375b164b1b671a051b741a341703175ba74ba71baa5b4a1b454b140b1
private theorem box19941_19_gram134_checked : box19941_19_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram134_run (by decide +kernel)

def box19941_19_gram130 : Tree 12 := .split 21 0x61526052653250b16320b0736052653250b14351632070b3b073b652605254b170b150b1b251b051b731 4 11 (58290243255844) box19941_19_gram131 box19941_19_gram134
private theorem box19941_19_gram130_checked : box19941_19_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram130_run box19941_19_gram130_left_eq box19941_19_gram130_right_eq box19941_19_gram131_checked box19941_19_gram134_checked

private def box19941_19_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram129_right.bind (run row19941Orientation.signs 32 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a6747183b67184b064b06120b6a7a6536052653250b140b1b67163208173b07380736052a5b174ba71baa3b7a1b487b381b370b350b1b051b731))).map Grid.toRows)
private def box19941_19_gram135_run0 : Option (Grid 12) := box19941_19_gram135_run0Rows.map Grid.ofRows
private theorem box19941_19_gram135_run0_eq : (box19941_19_gram129_right.bind (run row19941Orientation.signs 32 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a6747183b67184b064b06120b6a7a6536052653250b140b1b67163208173b07380736052a5b174ba71baa3b7a1b487b381b370b350b1b051b731)) = box19941_19_gram135_run0 := by decide +kernel

private def box19941_19_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram135_run0.bind (run row19941Orientation.signs 18 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120))).map Grid.toRows)
private def box19941_19_gram135_run32 : Option (Grid 12) := box19941_19_gram135_run32Rows.map Grid.ofRows
private theorem box19941_19_gram135_run32_eq : (box19941_19_gram135_run0.bind (run row19941Orientation.signs 18 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120)) = box19941_19_gram135_run32 := by decide +kernel

private theorem box19941_19_gram135_run : box19941_19_gram129_right.bind (run row19941Orientation.signs 50 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a6747183b67184b064b06120b6a7a6536052653250b140b1b67163208173b07380736052a5b174ba71baa3b7a1b487b381b370b350b1b051b731) = box19941_19_gram135_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a6747183b67184b064b06120b6a7a6536052653250b140b1b67163208173b07380736052a5b174ba71baa3b7a1b487b381b370b350b1b051b731 box19941_19_gram135_run0_eq (box19941_19_gram135_run32_eq)

private def box19941_19_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram135_run32 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram135_left : Option (Grid 12) := box19941_19_gram135_leftRows.map Grid.ofRows
private theorem box19941_19_gram135_left_eq : splitChild? row19941Orientation.signs box19941_19_gram135_run32 0 0 4 11 (58290243255844) false = box19941_19_gram135_left := by decide +kernel

private def box19941_19_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram135_run32 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram135_right : Option (Grid 12) := box19941_19_gram135_rightRows.map Grid.ofRows
private theorem box19941_19_gram135_right_eq : splitChild? row19941Orientation.signs box19941_19_gram135_run32 0 0 4 11 (58290243255844) true = box19941_19_gram135_right := by decide +kernel

private def box19941_19_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram135_left.bind (run row19941Orientation.signs 24 0x813080948173906292719761726190314031618043ba71baa1b461b460b486949184b654653254b163b143b184b064b0))).map Grid.toRows)
private def box19941_19_gram136_run0 : Option (Grid 12) := box19941_19_gram136_run0Rows.map Grid.ofRows
private theorem box19941_19_gram136_run0_eq : (box19941_19_gram135_left.bind (run row19941Orientation.signs 24 0x813080948173906292719761726190314031618043ba71baa1b461b460b486949184b654653254b163b143b184b064b0)) = box19941_19_gram136_run0 := by decide +kernel

private theorem box19941_19_gram136_run : box19941_19_gram135_left.bind (run row19941Orientation.signs 24 0x813080948173906292719761726190314031618043ba71baa1b461b460b486949184b654653254b163b143b184b064b0) = box19941_19_gram136_run0 :=
  box19941_19_gram136_run0_eq

def box19941_19_gram136 : Tree 12 := .close 24 0x813080948173906292719761726190314031618043ba71baa1b461b460b486949184b654653254b163b143b184b064b0
private theorem box19941_19_gram136_checked : box19941_19_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram136_run (by decide +kernel)

private def box19941_19_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram135_right.bind (run row19941Orientation.signs 25 0x80948073906292719761726161b460b49174b6546532703184b064b074ba71ba637575b4a1b49184653254b163b140b184b0))).map Grid.toRows)
private def box19941_19_gram137_run0 : Option (Grid 12) := box19941_19_gram137_run0Rows.map Grid.ofRows
private theorem box19941_19_gram137_run0_eq : (box19941_19_gram135_right.bind (run row19941Orientation.signs 25 0x80948073906292719761726161b460b49174b6546532703184b064b074ba71ba637575b4a1b49184653254b163b140b184b0)) = box19941_19_gram137_run0 := by decide +kernel

private theorem box19941_19_gram137_run : box19941_19_gram135_right.bind (run row19941Orientation.signs 25 0x80948073906292719761726161b460b49174b6546532703184b064b074ba71ba637575b4a1b49184653254b163b140b184b0) = box19941_19_gram137_run0 :=
  box19941_19_gram137_run0_eq

def box19941_19_gram137 : Tree 12 := .close 25 0x80948073906292719761726161b460b49174b6546532703184b064b074ba71ba637575b4a1b49184653254b163b140b184b0
private theorem box19941_19_gram137_checked : box19941_19_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram137_run (by decide +kernel)

def box19941_19_gram135 : Tree 12 := .split 50 0xb6a7a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a6747183b67184b064b06120b6a7a6536052653250b140b1b67163208173b07380736052a5b174ba71baa3b7a1b487b381b370b350b1b051b731 4 11 (58290243255844) box19941_19_gram136 box19941_19_gram137
private theorem box19941_19_gram135_checked : box19941_19_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram135_run box19941_19_gram135_left_eq box19941_19_gram135_right_eq box19941_19_gram136_checked box19941_19_gram137_checked

def box19941_19_gram129 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (81242858479228) box19941_19_gram130 box19941_19_gram135
private theorem box19941_19_gram129_checked : box19941_19_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram129_run box19941_19_gram129_left_eq box19941_19_gram129_right_eq box19941_19_gram130_checked box19941_19_gram135_checked

def box19941_19_gram127 : Tree 12 := .split 1 0xb341 3 11 (-128973364901238) box19941_19_gram128 box19941_19_gram129
theorem box19941_19_gram127_checked : box19941_19_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram127_run box19941_19_gram127_left_eq box19941_19_gram127_right_eq box19941_19_gram128_checked box19941_19_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
