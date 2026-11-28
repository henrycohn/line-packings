module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_20_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram129_right.bind (run row19941Orientation.signs 7 0x70b4b07370b4b341435174ba54b1))).map Grid.toRows)
private def box19941_20_gram141_run0 : Option (Grid 12) := box19941_20_gram141_run0Rows.map Grid.ofRows
private theorem box19941_20_gram141_run0_eq : (box19941_20_gram129_right.bind (run row19941Orientation.signs 7 0x70b4b07370b4b341435174ba54b1)) = box19941_20_gram141_run0 := by decide +kernel

private theorem box19941_20_gram141_run : box19941_20_gram129_right.bind (run row19941Orientation.signs 7 0x70b4b07370b4b341435174ba54b1) = box19941_20_gram141_run0 :=
  box19941_20_gram141_run0_eq

private def box19941_20_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram141_run0 0 0 3 11 (-128845016851565) false).map Grid.toRows)
private def box19941_20_gram141_left : Option (Grid 12) := box19941_20_gram141_leftRows.map Grid.ofRows
private theorem box19941_20_gram141_left_eq : splitChild? row19941Orientation.signs box19941_20_gram141_run0 0 0 3 11 (-128845016851565) false = box19941_20_gram141_left := by decide +kernel

private def box19941_20_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram141_run0 0 0 3 11 (-128845016851565) true).map Grid.toRows)
private def box19941_20_gram141_right : Option (Grid 12) := box19941_20_gram141_rightRows.map Grid.ofRows
private theorem box19941_20_gram141_right_eq : splitChild? row19941Orientation.signs box19941_20_gram141_run0 0 0 3 11 (-128845016851565) true = box19941_20_gram141_right := by decide +kernel

private def box19941_20_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram141_left.bind (run row19941Orientation.signs 32 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173b073605250b1b671b341403184b064b043b0b6a7b974a67487b381b37183b073605250b17081b341403174ba93b887b381b3b07365b264b143b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram142_run0 : Option (Grid 12) := box19941_20_gram142_run0Rows.map Grid.ofRows
private theorem box19941_20_gram142_run0_eq : (box19941_20_gram141_left.bind (run row19941Orientation.signs 32 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173b073605250b1b671b341403184b064b043b0b6a7b974a67487b381b37183b073605250b17081b341403174ba93b887b381b3b07365b264b143b1b671b731b031)) = box19941_20_gram142_run0 := by decide +kernel

private def box19941_20_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram142_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173))).map Grid.toRows)
private def box19941_20_gram142_run32 : Option (Grid 12) := box19941_20_gram142_run32Rows.map Grid.ofRows
private theorem box19941_20_gram142_run32_eq : (box19941_20_gram142_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173)) = box19941_20_gram142_run32 := by decide +kernel

private def box19941_20_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram142_run32.bind (run row19941Orientation.signs 23 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120))).map Grid.toRows)
private def box19941_20_gram142_run64 : Option (Grid 12) := box19941_20_gram142_run64Rows.map Grid.ofRows
private theorem box19941_20_gram142_run64_eq : (box19941_20_gram142_run32.bind (run row19941Orientation.signs 23 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120)) = box19941_20_gram142_run64 := by decide +kernel

private theorem box19941_20_gram142_run : box19941_20_gram141_left.bind (run row19941Orientation.signs 87 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173b073605250b1b671b341403184b064b043b0b6a7b974a67487b381b37183b073605250b17081b341403174ba93b887b381b3b07365b264b143b1b671b731b031) = box19941_20_gram142_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173b073605250b1b671b341403184b064b043b0b6a7b974a67487b381b37183b073605250b17081b341403174ba93b887b381b3b07365b264b143b1b671b731b031 box19941_20_gram142_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173 box19941_20_gram142_run32_eq (box19941_20_gram142_run64_eq))

def box19941_20_gram142 : Tree 12 := .close 87 0x9130931093b891b4906292b19081b980b940b26560b491749062605292b150b1b67197619031403143b0b9806120b6a79076b26561b460b4a67491748173b07380736052653243b150b19781b671b34190317031403164b043b063206120b6a760b49184a67487b381b371838173b073605250b1b671b341403184b064b043b0b6a7b974a67487b381b37183b073605250b17081b341403174ba93b887b381b3b07365b264b143b1b671b731b031
private theorem box19941_20_gram142_checked : box19941_20_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram142_run (by decide +kernel)

private def box19941_20_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram141_right.bind (run row19941Orientation.signs 9 0x7081657161208173605250b187b381b3b073))).map Grid.toRows)
private def box19941_20_gram143_run0 : Option (Grid 12) := box19941_20_gram143_run0Rows.map Grid.ofRows
private theorem box19941_20_gram143_run0_eq : (box19941_20_gram141_right.bind (run row19941Orientation.signs 9 0x7081657161208173605250b187b381b3b073)) = box19941_20_gram143_run0 := by decide +kernel

private theorem box19941_20_gram143_run : box19941_20_gram141_right.bind (run row19941Orientation.signs 9 0x7081657161208173605250b187b381b3b073) = box19941_20_gram143_run0 :=
  box19941_20_gram143_run0_eq

private def box19941_20_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram143_run0 0 0 1 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram143_left : Option (Grid 12) := box19941_20_gram143_leftRows.map Grid.ofRows
private theorem box19941_20_gram143_left_eq : splitChild? row19941Orientation.signs box19941_20_gram143_run0 0 0 1 11 (81674856769580) false = box19941_20_gram143_left := by decide +kernel

private def box19941_20_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram143_run0 0 0 1 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram143_right : Option (Grid 12) := box19941_20_gram143_rightRows.map Grid.ofRows
private theorem box19941_20_gram143_right_eq : splitChild? row19941Orientation.signs box19941_20_gram143_run0 0 0 1 11 (81674856769580) true = box19941_20_gram143_right := by decide +kernel

private def box19941_20_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram143_left.bind (run row19941Orientation.signs 22 0x64b161b464b1b67161526532632060526532b07350b14351632071baa1b470b3b073b65254b1b251b051b731))).map Grid.toRows)
private def box19941_20_gram144_run0 : Option (Grid 12) := box19941_20_gram144_run0Rows.map Grid.ofRows
private theorem box19941_20_gram144_run0_eq : (box19941_20_gram143_left.bind (run row19941Orientation.signs 22 0x64b161b464b1b67161526532632060526532b07350b14351632071baa1b470b3b073b65254b1b251b051b731)) = box19941_20_gram144_run0 := by decide +kernel

private theorem box19941_20_gram144_run : box19941_20_gram143_left.bind (run row19941Orientation.signs 22 0x64b161b464b1b67161526532632060526532b07350b14351632071baa1b470b3b073b65254b1b251b051b731) = box19941_20_gram144_run0 :=
  box19941_20_gram144_run0_eq

private def box19941_20_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram144_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram144_left : Option (Grid 12) := box19941_20_gram144_leftRows.map Grid.ofRows
private theorem box19941_20_gram144_left_eq : splitChild? row19941Orientation.signs box19941_20_gram144_run0 0 0 4 11 (58767201607448) false = box19941_20_gram144_left := by decide +kernel

private def box19941_20_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram144_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram144_right : Option (Grid 12) := box19941_20_gram144_rightRows.map Grid.ofRows
private theorem box19941_20_gram144_right_eq : splitChild? row19941Orientation.signs box19941_20_gram144_run0 0 0 4 11 (58767201607448) true = box19941_20_gram144_right := by decide +kernel

private def box19941_20_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram144_left.bind (run row19941Orientation.signs 14 0xb6a7a630b671a3414351a0517031612071baa5b4a1b460b454b140b1))).map Grid.toRows)
private def box19941_20_gram145_run0 : Option (Grid 12) := box19941_20_gram145_run0Rows.map Grid.ofRows
private theorem box19941_20_gram145_run0_eq : (box19941_20_gram144_left.bind (run row19941Orientation.signs 14 0xb6a7a630b671a3414351a0517031612071baa5b4a1b460b454b140b1)) = box19941_20_gram145_run0 := by decide +kernel

private theorem box19941_20_gram145_run : box19941_20_gram144_left.bind (run row19941Orientation.signs 14 0xb6a7a630b671a3414351a0517031612071baa5b4a1b460b454b140b1) = box19941_20_gram145_run0 :=
  box19941_20_gram145_run0_eq

private def box19941_20_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram145_run0 0 0 3 11 (-122440678182172) false).map Grid.toRows)
private def box19941_20_gram145_left : Option (Grid 12) := box19941_20_gram145_leftRows.map Grid.ofRows
private theorem box19941_20_gram145_left_eq : splitChild? row19941Orientation.signs box19941_20_gram145_run0 0 0 3 11 (-122440678182172) false = box19941_20_gram145_left := by decide +kernel

private def box19941_20_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram145_run0 0 0 3 11 (-122440678182172) true).map Grid.toRows)
private def box19941_20_gram145_right : Option (Grid 12) := box19941_20_gram145_rightRows.map Grid.ofRows
private theorem box19941_20_gram145_right_eq : splitChild? row19941Orientation.signs box19941_20_gram145_run0 0 0 3 11 (-122440678182172) true = box19941_20_gram145_right := by decide +kernel

private def box19941_20_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram145_left.bind (run row19941Orientation.signs 31 0x80949062927197617261618061b460b48694918464b19781903184b0b68061808694918481738073703184b064b071ba93b8b6a761b487b381b3b671b731))).map Grid.toRows)
private def box19941_20_gram146_run0 : Option (Grid 12) := box19941_20_gram146_run0Rows.map Grid.ofRows
private theorem box19941_20_gram146_run0_eq : (box19941_20_gram145_left.bind (run row19941Orientation.signs 31 0x80949062927197617261618061b460b48694918464b19781903184b0b68061808694918481738073703184b064b071ba93b8b6a761b487b381b3b671b731)) = box19941_20_gram146_run0 := by decide +kernel

private theorem box19941_20_gram146_run : box19941_20_gram145_left.bind (run row19941Orientation.signs 31 0x80949062927197617261618061b460b48694918464b19781903184b0b68061808694918481738073703184b064b071ba93b8b6a761b487b381b3b671b731) = box19941_20_gram146_run0 :=
  box19941_20_gram146_run0_eq

def box19941_20_gram146 : Tree 12 := .close 31 0x80949062927197617261618061b460b48694918464b19781903184b0b68061808694918481738073703184b064b071ba93b8b6a761b487b381b3b671b731
private theorem box19941_20_gram146_checked : box19941_20_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram146_run (by decide +kernel)

private def box19941_20_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram145_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b68065208694b054506260b4978164b0b680b6a78694904184b064b0b680a6306320b6a78694918481738073605250b140b184b064b0a630a0b460b487b381b380b3b073))).map Grid.toRows)
private def box19941_20_gram147_run0 : Option (Grid 12) := box19941_20_gram147_run0Rows.map Grid.ofRows
private theorem box19941_20_gram147_run0_eq : (box19941_20_gram145_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b68065208694b054506260b4978164b0b680b6a78694904184b064b0b680a6306320b6a78694918481738073605250b140b184b064b0a630a0b460b487b381b380b3b073)) = box19941_20_gram147_run0 := by decide +kernel

private def box19941_20_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram147_run0.bind (run row19941Orientation.signs 23 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b6806520))).map Grid.toRows)
private def box19941_20_gram147_run32 : Option (Grid 12) := box19941_20_gram147_run32Rows.map Grid.ofRows
private theorem box19941_20_gram147_run32_eq : (box19941_20_gram147_run0.bind (run row19941Orientation.signs 23 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b6806520)) = box19941_20_gram147_run32 := by decide +kernel

private theorem box19941_20_gram147_run : box19941_20_gram145_right.bind (run row19941Orientation.signs 55 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b68065208694b054506260b4978164b0b680b6a78694904184b064b0b680a6306320b6a78694918481738073605250b140b184b064b0a630a0b460b487b381b380b3b073) = box19941_20_gram147_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b68065208694b054506260b4978164b0b680b6a78694904184b064b0b680a6306320b6a78694918481738073605250b140b184b064b0a630a0b460b487b381b380b3b073 box19941_20_gram147_run0_eq (box19941_20_gram147_run32_eq)

def box19941_20_gram147 : Tree 12 := .close 55 0x8094906292719761613061b460b4918484b063b0b6806370726060b4869480b370b36052b05184b064b0b68065208694b054506260b4978164b0b680b6a78694904184b064b0b680a6306320b6a78694918481738073605250b140b184b064b0a630a0b460b487b381b380b3b073
private theorem box19941_20_gram147_checked : box19941_20_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram147_run (by decide +kernel)

def box19941_20_gram145 : Tree 12 := .split 14 0xb6a7a630b671a3414351a0517031612071baa5b4a1b460b454b140b1 3 11 (-122440678182172) box19941_20_gram146 box19941_20_gram147
private theorem box19941_20_gram145_checked : box19941_20_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram145_run box19941_20_gram145_left_eq box19941_20_gram145_right_eq box19941_20_gram146_checked box19941_20_gram147_checked

private def box19941_20_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram144_right.bind (run row19941Orientation.signs 32 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052653275b164b150b140b1b7a1b671b7416370612074bab6a761b460b4b073a65364b1b671b741a3417031612075ba74ba71baa5b4a1b461b460b474b154b140b1))).map Grid.toRows)
private def box19941_20_gram148_run0 : Option (Grid 12) := box19941_20_gram148_run0Rows.map Grid.ofRows
private theorem box19941_20_gram148_run0_eq : (box19941_20_gram144_right.bind (run row19941Orientation.signs 32 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052653275b164b150b140b1b7a1b671b7416370612074bab6a761b460b4b073a65364b1b671b741a3417031612075ba74ba71baa5b4a1b461b460b474b154b140b1)) = box19941_20_gram148_run0 := by decide +kernel

private def box19941_20_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram148_run0.bind (run row19941Orientation.signs 29 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052))).map Grid.toRows)
private def box19941_20_gram148_run32 : Option (Grid 12) := box19941_20_gram148_run32Rows.map Grid.ofRows
private theorem box19941_20_gram148_run32_eq : (box19941_20_gram148_run0.bind (run row19941Orientation.signs 29 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052)) = box19941_20_gram148_run32 := by decide +kernel

private theorem box19941_20_gram148_run : box19941_20_gram144_right.bind (run row19941Orientation.signs 61 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052653275b164b150b140b1b7a1b671b7416370612074bab6a761b460b4b073a65364b1b671b741a3417031612075ba74ba71baa5b4a1b461b460b474b154b140b1) = box19941_20_gram148_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052653275b164b150b140b1b7a1b671b7416370612074bab6a761b460b4b073a65364b1b671b741a3417031612075ba74ba71baa5b4a1b461b460b474b154b140b1 box19941_20_gram148_run0_eq (box19941_20_gram148_run32_eq)

def box19941_20_gram148 : Tree 12 := .close 61 0xb460b64064977496976575b495a4a9749574a9649764b073b063653264b1b6a1b671b7417541637074ba61a7a67561b460b4b654a65361526052653275b164b150b140b1b7a1b671b7416370612074bab6a761b460b4b073a65364b1b671b741a3417031612075ba74ba71baa5b4a1b461b460b474b154b140b1
private theorem box19941_20_gram148_checked : box19941_20_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram144_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram148_run (by decide +kernel)

def box19941_20_gram144 : Tree 12 := .split 22 0x64b161b464b1b67161526532632060526532b07350b14351632071baa1b470b3b073b65254b1b251b051b731 4 11 (58767201607448) box19941_20_gram145 box19941_20_gram148
private theorem box19941_20_gram144_checked : box19941_20_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram144_run box19941_20_gram144_left_eq box19941_20_gram144_right_eq box19941_20_gram145_checked box19941_20_gram148_checked

private def box19941_20_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram143_right.bind (run row19941Orientation.signs 32 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173a6536052653250b140b1b67164b063206120b6a77183b0738073a65360526532a5b150b1b671a341632074baa1b487b381b370b3b073605243b150b1b051b731))).map Grid.toRows)
private def box19941_20_gram149_run0 : Option (Grid 12) := box19941_20_gram149_run0Rows.map Grid.ofRows
private theorem box19941_20_gram149_run0_eq : (box19941_20_gram143_right.bind (run row19941Orientation.signs 32 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173a6536052653250b140b1b67164b063206120b6a77183b0738073a65360526532a5b150b1b671a341632074baa1b487b381b370b3b073605243b150b1b051b731)) = box19941_20_gram149_run0 := by decide +kernel

private def box19941_20_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram149_run0.bind (run row19941Orientation.signs 27 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173))).map Grid.toRows)
private def box19941_20_gram149_run32 : Option (Grid 12) := box19941_20_gram149_run32Rows.map Grid.ofRows
private theorem box19941_20_gram149_run32_eq : (box19941_20_gram149_run0.bind (run row19941Orientation.signs 27 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173)) = box19941_20_gram149_run32 := by decide +kernel

private theorem box19941_20_gram149_run : box19941_20_gram143_right.bind (run row19941Orientation.signs 59 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173a6536052653250b140b1b67164b063206120b6a77183b0738073a65360526532a5b150b1b671a341632074baa1b487b381b370b3b073605243b150b1b051b731) = box19941_20_gram149_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173a6536052653250b140b1b67164b063206120b6a77183b0738073a65360526532a5b150b1b671a341632074baa1b487b381b370b3b073605243b150b1b051b731 box19941_20_gram149_run0_eq (box19941_20_gram149_run32_eq)

private def box19941_20_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram149_run32 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram149_left : Option (Grid 12) := box19941_20_gram149_leftRows.map Grid.ofRows
private theorem box19941_20_gram149_left_eq : splitChild? row19941Orientation.signs box19941_20_gram149_run32 0 0 4 11 (58767201607448) false = box19941_20_gram149_left := by decide +kernel

private def box19941_20_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram149_run32 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram149_right : Option (Grid 12) := box19941_20_gram149_rightRows.map Grid.ofRows
private theorem box19941_20_gram149_right_eq : splitChild? row19941Orientation.signs box19941_20_gram149_run32 0 0 4 11 (58767201607448) true = box19941_20_gram149_right := by decide +kernel

private def box19941_20_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram149_left.bind (run row19941Orientation.signs 21 0x40988094906292719761726190414031618043ba71baa1b461b460b486949184b65454b143b184b064b0))).map Grid.toRows)
private def box19941_20_gram150_run0 : Option (Grid 12) := box19941_20_gram150_run0Rows.map Grid.ofRows
private theorem box19941_20_gram150_run0_eq : (box19941_20_gram149_left.bind (run row19941Orientation.signs 21 0x40988094906292719761726190414031618043ba71baa1b461b460b486949184b65454b143b184b064b0)) = box19941_20_gram150_run0 := by decide +kernel

private theorem box19941_20_gram150_run : box19941_20_gram149_left.bind (run row19941Orientation.signs 21 0x40988094906292719761726190414031618043ba71baa1b461b460b486949184b65454b143b184b064b0) = box19941_20_gram150_run0 :=
  box19941_20_gram150_run0_eq

def box19941_20_gram150 : Tree 12 := .close 21 0x40988094906292719761726190414031618043ba71baa1b461b460b486949184b65454b143b184b064b0
private theorem box19941_20_gram150_checked : box19941_20_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram150_run (by decide +kernel)

private def box19941_20_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram149_right.bind (run row19941Orientation.signs 28 0x4098809480739062605250b140b19271976172619041703184b0618071baa1b461b460b486949184b65487b3b07354b140b1b34184b043b0))).map Grid.toRows)
private def box19941_20_gram151_run0 : Option (Grid 12) := box19941_20_gram151_run0Rows.map Grid.ofRows
private theorem box19941_20_gram151_run0_eq : (box19941_20_gram149_right.bind (run row19941Orientation.signs 28 0x4098809480739062605250b140b19271976172619041703184b0618071baa1b461b460b486949184b65487b3b07354b140b1b34184b043b0)) = box19941_20_gram151_run0 := by decide +kernel

private theorem box19941_20_gram151_run : box19941_20_gram149_right.bind (run row19941Orientation.signs 28 0x4098809480739062605250b140b19271976172619041703184b0618071baa1b461b460b486949184b65487b3b07354b140b1b34184b043b0) = box19941_20_gram151_run0 :=
  box19941_20_gram151_run0_eq

def box19941_20_gram151 : Tree 12 := .close 28 0x4098809480739062605250b140b19271976172619041703184b0618071baa1b461b460b486949184b65487b3b07354b140b1b34184b043b0
private theorem box19941_20_gram151_checked : box19941_20_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram149_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram151_run (by decide +kernel)

def box19941_20_gram149 : Tree 12 := .split 59 0x653263b16120b6a760b4a674b67164b06120b6a760b4a6749781b67164b06120b6a760b49184a674b67184b064b06120b6a760b48173a6536052653250b140b1b67164b063206120b6a77183b0738073a65360526532a5b150b1b671a341632074baa1b487b381b370b3b073605243b150b1b051b731 4 11 (58767201607448) box19941_20_gram150 box19941_20_gram151
private theorem box19941_20_gram149_checked : box19941_20_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram149_run box19941_20_gram149_left_eq box19941_20_gram149_right_eq box19941_20_gram150_checked box19941_20_gram151_checked

def box19941_20_gram143 : Tree 12 := .split 9 0x7081657161208173605250b187b381b3b073 1 11 (81674856769580) box19941_20_gram144 box19941_20_gram149
private theorem box19941_20_gram143_checked : box19941_20_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram143_run box19941_20_gram143_left_eq box19941_20_gram143_right_eq box19941_20_gram144_checked box19941_20_gram149_checked

def box19941_20_gram141 : Tree 12 := .split 7 0x70b4b07370b4b341435174ba54b1 3 11 (-128845016851565) box19941_20_gram142 box19941_20_gram143
theorem box19941_20_gram141_checked : box19941_20_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram141_run box19941_20_gram141_left_eq box19941_20_gram141_right_eq box19941_20_gram142_checked box19941_20_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
