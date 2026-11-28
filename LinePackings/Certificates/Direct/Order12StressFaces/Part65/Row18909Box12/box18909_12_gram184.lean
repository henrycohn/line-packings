module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram183_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_12_gram184_run0 : Option (Grid 12) := box18909_12_gram184_run0Rows.map Grid.ofRows
private theorem box18909_12_gram184_run0_eq : (box18909_12_gram183_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_12_gram184_run0 := by decide +kernel

private theorem box18909_12_gram184_run : box18909_12_gram183_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_12_gram184_run0 :=
  box18909_12_gram184_run0_eq

private def box18909_12_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram184_run0 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram184_left : Option (Grid 12) := box18909_12_gram184_leftRows.map Grid.ofRows
private theorem box18909_12_gram184_left_eq : splitChild? row18909Orientation.signs box18909_12_gram184_run0 0 0 1 9 (55829898340168) false = box18909_12_gram184_left := by decide +kernel

private def box18909_12_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram184_run0 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram184_right : Option (Grid 12) := box18909_12_gram184_rightRows.map Grid.ofRows
private theorem box18909_12_gram184_right_eq : splitChild? row18909Orientation.signs box18909_12_gram184_run0 0 0 1 9 (55829898340168) true = box18909_12_gram184_right := by decide +kernel

private theorem box18909_12_gram185_run : box18909_12_gram184_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram184_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram184_left

private def box18909_12_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram184_left 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18909_12_gram185_left : Option (Grid 12) := box18909_12_gram185_leftRows.map Grid.ofRows
private theorem box18909_12_gram185_left_eq : splitChild? row18909Orientation.signs box18909_12_gram184_left 0 0 3 9 (-94839057151027) false = box18909_12_gram185_left := by decide +kernel

private def box18909_12_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram184_left 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18909_12_gram185_right : Option (Grid 12) := box18909_12_gram185_rightRows.map Grid.ofRows
private theorem box18909_12_gram185_right_eq : splitChild? row18909Orientation.signs box18909_12_gram184_left 0 0 3 9 (-94839057151027) true = box18909_12_gram185_right := by decide +kernel

private def box18909_12_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram185_left.bind (run row18909Orientation.signs 4 0x6390639771939031))).map Grid.toRows)
private def box18909_12_gram186_run0 : Option (Grid 12) := box18909_12_gram186_run0Rows.map Grid.ofRows
private theorem box18909_12_gram186_run0_eq : (box18909_12_gram185_left.bind (run row18909Orientation.signs 4 0x6390639771939031)) = box18909_12_gram186_run0 := by decide +kernel

private theorem box18909_12_gram186_run : box18909_12_gram185_left.bind (run row18909Orientation.signs 4 0x6390639771939031) = box18909_12_gram186_run0 :=
  box18909_12_gram186_run0_eq

private def box18909_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram186_run0 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram186_left : Option (Grid 12) := box18909_12_gram186_leftRows.map Grid.ofRows
private theorem box18909_12_gram186_left_eq : splitChild? row18909Orientation.signs box18909_12_gram186_run0 0 0 5 9 (84256902250227) false = box18909_12_gram186_left := by decide +kernel

private def box18909_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram186_run0 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram186_right : Option (Grid 12) := box18909_12_gram186_rightRows.map Grid.ofRows
private theorem box18909_12_gram186_right_eq : splitChild? row18909Orientation.signs box18909_12_gram186_run0 0 0 5 9 (84256902250227) true = box18909_12_gram186_right := by decide +kernel

private def box18909_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram186_left.bind (run row18909Orientation.signs 21 0x6395215365323210639521535397653275a1a195a9716395a195a971a1957593925361526532a971a195))).map Grid.toRows)
private def box18909_12_gram187_run0 : Option (Grid 12) := box18909_12_gram187_run0Rows.map Grid.ofRows
private theorem box18909_12_gram187_run0_eq : (box18909_12_gram186_left.bind (run row18909Orientation.signs 21 0x6395215365323210639521535397653275a1a195a9716395a195a971a1957593925361526532a971a195)) = box18909_12_gram187_run0 := by decide +kernel

private theorem box18909_12_gram187_run : box18909_12_gram186_left.bind (run row18909Orientation.signs 21 0x6395215365323210639521535397653275a1a195a9716395a195a971a1957593925361526532a971a195) = box18909_12_gram187_run0 :=
  box18909_12_gram187_run0_eq

private def box18909_12_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram187_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram187_left : Option (Grid 12) := box18909_12_gram187_leftRows.map Grid.ofRows
private theorem box18909_12_gram187_left_eq : splitChild? row18909Orientation.signs box18909_12_gram187_run0 0 0 1 9 (41209029912313) false = box18909_12_gram187_left := by decide +kernel

private def box18909_12_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram187_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram187_right : Option (Grid 12) := box18909_12_gram187_rightRows.map Grid.ofRows
private theorem box18909_12_gram187_right_eq : splitChild? row18909Orientation.signs box18909_12_gram187_run0 0 0 1 9 (41209029912313) true = box18909_12_gram187_right := by decide +kernel

private def box18909_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram187_left.bind (run row18909Orientation.signs 32 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a195219586536152653275a1a691a391a971a95198418541a83121303210a397539792a56395a19561957193215381436532a89175915491a39153914391a291a971a951983121303210))).map Grid.toRows)
private def box18909_12_gram188_run0 : Option (Grid 12) := box18909_12_gram188_run0Rows.map Grid.ofRows
private theorem box18909_12_gram188_run0_eq : (box18909_12_gram187_left.bind (run row18909Orientation.signs 32 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a195219586536152653275a1a691a391a971a95198418541a83121303210a397539792a56395a19561957193215381436532a89175915491a39153914391a291a971a951983121303210)) = box18909_12_gram188_run0 := by decide +kernel

private def box18909_12_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram188_run0.bind (run row18909Orientation.signs 25 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a1952195865361526532))).map Grid.toRows)
private def box18909_12_gram188_run32 : Option (Grid 12) := box18909_12_gram188_run32Rows.map Grid.ofRows
private theorem box18909_12_gram188_run32_eq : (box18909_12_gram188_run0.bind (run row18909Orientation.signs 25 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a1952195865361526532)) = box18909_12_gram188_run32 := by decide +kernel

private theorem box18909_12_gram188_run : box18909_12_gram187_left.bind (run row18909Orientation.signs 57 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a195219586536152653275a1a691a391a971a95198418541a83121303210a397539792a56395a19561957193215381436532a89175915491a39153914391a291a971a951983121303210) = box18909_12_gram188_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a195219586536152653275a1a691a391a971a95198418541a83121303210a397539792a56395a19561957193215381436532a89175915491a39153914391a291a971a951983121303210 box18909_12_gram188_run0_eq (box18909_12_gram188_run32_eq)

def box18909_12_gram188 : Tree 12 := .close 57 0x53868576869563956385986587a3653275a17691a391a971321086ba63bab3a8a3975397a8b66395a195219586536152653275a1a691a391a971a95198418541a83121303210a397539792a56395a19561957193215381436532a89175915491a39153914391a291a971a951983121303210
private theorem box18909_12_gram188_checked : box18909_12_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram187_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram188_run (by decide +kernel)

private def box18909_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram187_right.bind (run row18909Orientation.signs 27 0x6152653265916321532121303210219692a56395619561946532a291a971213032102196649561956194719364536532549143913210))).map Grid.toRows)
private def box18909_12_gram189_run0 : Option (Grid 12) := box18909_12_gram189_run0Rows.map Grid.ofRows
private theorem box18909_12_gram189_run0_eq : (box18909_12_gram187_right.bind (run row18909Orientation.signs 27 0x6152653265916321532121303210219692a56395619561946532a291a971213032102196649561956194719364536532549143913210)) = box18909_12_gram189_run0 := by decide +kernel

private theorem box18909_12_gram189_run : box18909_12_gram187_right.bind (run row18909Orientation.signs 27 0x6152653265916321532121303210219692a56395619561946532a291a971213032102196649561956194719364536532549143913210) = box18909_12_gram189_run0 :=
  box18909_12_gram189_run0_eq

def box18909_12_gram189 : Tree 12 := .close 27 0x6152653265916321532121303210219692a56395619561946532a291a971213032102196649561956194719364536532549143913210
private theorem box18909_12_gram189_checked : box18909_12_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram187_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram189_run (by decide +kernel)

def box18909_12_gram187 : Tree 12 := .split 21 0x6395215365323210639521535397653275a1a195a9716395a195a971a1957593925361526532a971a195 1 9 (41209029912313) box18909_12_gram188 box18909_12_gram189
private theorem box18909_12_gram187_checked : box18909_12_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram186_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram187_run box18909_12_gram187_left_eq box18909_12_gram187_right_eq box18909_12_gram188_checked box18909_12_gram189_checked

private def box18909_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram186_right.bind (run row18909Orientation.signs 32 0x639561526532a03121303210a39753976395a1952195a052653275a1a971a9512130321092a56395a19521956532a971a951539792a56395a19575a1a971a951a195a291a971a9519251a195a971a1956195))).map Grid.toRows)
private def box18909_12_gram190_run0 : Option (Grid 12) := box18909_12_gram190_run0Rows.map Grid.ofRows
private theorem box18909_12_gram190_run0_eq : (box18909_12_gram186_right.bind (run row18909Orientation.signs 32 0x639561526532a03121303210a39753976395a1952195a052653275a1a971a9512130321092a56395a19521956532a971a951539792a56395a19575a1a971a951a195a291a971a9519251a195a971a1956195)) = box18909_12_gram190_run0 := by decide +kernel

private def box18909_12_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram190_run0.bind (run row18909Orientation.signs 9 0x639561526532a03121303210a39753976395))).map Grid.toRows)
private def box18909_12_gram190_run32 : Option (Grid 12) := box18909_12_gram190_run32Rows.map Grid.ofRows
private theorem box18909_12_gram190_run32_eq : (box18909_12_gram190_run0.bind (run row18909Orientation.signs 9 0x639561526532a03121303210a39753976395)) = box18909_12_gram190_run32 := by decide +kernel

private theorem box18909_12_gram190_run : box18909_12_gram186_right.bind (run row18909Orientation.signs 41 0x639561526532a03121303210a39753976395a1952195a052653275a1a971a9512130321092a56395a19521956532a971a951539792a56395a19575a1a971a951a195a291a971a9519251a195a971a1956195) = box18909_12_gram190_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x639561526532a03121303210a39753976395a1952195a052653275a1a971a9512130321092a56395a19521956532a971a951539792a56395a19575a1a971a951a195a291a971a9519251a195a971a1956195 box18909_12_gram190_run0_eq (box18909_12_gram190_run32_eq)

private def box18909_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram190_run32 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram190_left : Option (Grid 12) := box18909_12_gram190_leftRows.map Grid.ofRows
private theorem box18909_12_gram190_left_eq : splitChild? row18909Orientation.signs box18909_12_gram190_run32 0 0 1 9 (41209029912313) false = box18909_12_gram190_left := by decide +kernel

private def box18909_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram190_run32 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram190_right : Option (Grid 12) := box18909_12_gram190_rightRows.map Grid.ofRows
private theorem box18909_12_gram190_right_eq : splitChild? row18909Orientation.signs box18909_12_gram190_run32 0 0 1 9 (41209029912313) true = box18909_12_gram190_right := by decide +kernel

private def box18909_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram190_left.bind (run row18909Orientation.signs 8 0xa197a1957193a97393a1a391a951a931))).map Grid.toRows)
private def box18909_12_gram191_run0 : Option (Grid 12) := box18909_12_gram191_run0Rows.map Grid.ofRows
private theorem box18909_12_gram191_run0_eq : (box18909_12_gram190_left.bind (run row18909Orientation.signs 8 0xa197a1957193a97393a1a391a951a931)) = box18909_12_gram191_run0 := by decide +kernel

private theorem box18909_12_gram191_run : box18909_12_gram190_left.bind (run row18909Orientation.signs 8 0xa197a1957193a97393a1a391a951a931) = box18909_12_gram191_run0 :=
  box18909_12_gram191_run0_eq

def box18909_12_gram191 : Tree 12 := .close 8 0xa197a1957193a97393a1a391a951a931
private theorem box18909_12_gram191_checked : box18909_12_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram190_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram191_run (by decide +kernel)

private def box18909_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram190_right.bind (run row18909Orientation.signs 32 0x53b8b3a85397a8b685b6b5a6b3a6865363a2a352a632653275a163a1a691a291a97192618541a831a6212130a2103210a3972196a195619471936453814361526532a691549163914391a9513210))).map Grid.toRows)
private def box18909_12_gram192_run0 : Option (Grid 12) := box18909_12_gram192_run0Rows.map Grid.ofRows
private theorem box18909_12_gram192_run0_eq : (box18909_12_gram190_right.bind (run row18909Orientation.signs 32 0x53b8b3a85397a8b685b6b5a6b3a6865363a2a352a632653275a163a1a691a291a97192618541a831a6212130a2103210a3972196a195619471936453814361526532a691549163914391a9513210)) = box18909_12_gram192_run0 := by decide +kernel

private def box18909_12_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram192_run0.bind (run row18909Orientation.signs 7 0x53b8b3a85397a8b685b6b5a6b3a6))).map Grid.toRows)
private def box18909_12_gram192_run32 : Option (Grid 12) := box18909_12_gram192_run32Rows.map Grid.ofRows
private theorem box18909_12_gram192_run32_eq : (box18909_12_gram192_run0.bind (run row18909Orientation.signs 7 0x53b8b3a85397a8b685b6b5a6b3a6)) = box18909_12_gram192_run32 := by decide +kernel

private theorem box18909_12_gram192_run : box18909_12_gram190_right.bind (run row18909Orientation.signs 39 0x53b8b3a85397a8b685b6b5a6b3a6865363a2a352a632653275a163a1a691a291a97192618541a831a6212130a2103210a3972196a195619471936453814361526532a691549163914391a9513210) = box18909_12_gram192_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x53b8b3a85397a8b685b6b5a6b3a6865363a2a352a632653275a163a1a691a291a97192618541a831a6212130a2103210a3972196a195619471936453814361526532a691549163914391a9513210 box18909_12_gram192_run0_eq (box18909_12_gram192_run32_eq)

def box18909_12_gram192 : Tree 12 := .close 39 0x53b8b3a85397a8b685b6b5a6b3a6865363a2a352a632653275a163a1a691a291a97192618541a831a6212130a2103210a3972196a195619471936453814361526532a691549163914391a9513210
private theorem box18909_12_gram192_checked : box18909_12_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram190_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram192_run (by decide +kernel)

def box18909_12_gram190 : Tree 12 := .split 41 0x639561526532a03121303210a39753976395a1952195a052653275a1a971a9512130321092a56395a19521956532a971a951539792a56395a19575a1a971a951a195a291a971a9519251a195a971a1956195 1 9 (41209029912313) box18909_12_gram191 box18909_12_gram192
private theorem box18909_12_gram190_checked : box18909_12_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram186_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram190_run box18909_12_gram190_left_eq box18909_12_gram190_right_eq box18909_12_gram191_checked box18909_12_gram192_checked

def box18909_12_gram186 : Tree 12 := .split 4 0x6390639771939031 5 9 (84256902250227) box18909_12_gram187 box18909_12_gram190
private theorem box18909_12_gram186_checked : box18909_12_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram185_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram186_run box18909_12_gram186_left_eq box18909_12_gram186_right_eq box18909_12_gram187_checked box18909_12_gram190_checked

private def box18909_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram185_right.bind (run row18909Orientation.signs 32 0x219360529251905192315021213032102193a971925121303210a1952193a9719251923121303210a19521303210219392519231213032102193a971925121303210a195659371932153539192319031))).map Grid.toRows)
private def box18909_12_gram193_run0 : Option (Grid 12) := box18909_12_gram193_run0Rows.map Grid.ofRows
private theorem box18909_12_gram193_run0_eq : (box18909_12_gram185_right.bind (run row18909Orientation.signs 32 0x219360529251905192315021213032102193a971925121303210a1952193a9719251923121303210a19521303210219392519231213032102193a971925121303210a195659371932153539192319031)) = box18909_12_gram193_run0 := by decide +kernel

private def box18909_12_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram193_run0.bind (run row18909Orientation.signs 8 0x21936052925190519231502121303210))).map Grid.toRows)
private def box18909_12_gram193_run32 : Option (Grid 12) := box18909_12_gram193_run32Rows.map Grid.ofRows
private theorem box18909_12_gram193_run32_eq : (box18909_12_gram193_run0.bind (run row18909Orientation.signs 8 0x21936052925190519231502121303210)) = box18909_12_gram193_run32 := by decide +kernel

private theorem box18909_12_gram193_run : box18909_12_gram185_right.bind (run row18909Orientation.signs 40 0x219360529251905192315021213032102193a971925121303210a1952193a9719251923121303210a19521303210219392519231213032102193a971925121303210a195659371932153539192319031) = box18909_12_gram193_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x219360529251905192315021213032102193a971925121303210a1952193a9719251923121303210a19521303210219392519231213032102193a971925121303210a195659371932153539192319031 box18909_12_gram193_run0_eq (box18909_12_gram193_run32_eq)

private def box18909_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram193_run32 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram193_left : Option (Grid 12) := box18909_12_gram193_leftRows.map Grid.ofRows
private theorem box18909_12_gram193_left_eq : splitChild? row18909Orientation.signs box18909_12_gram193_run32 0 0 5 9 (84256902250227) false = box18909_12_gram193_left := by decide +kernel

private def box18909_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram193_run32 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram193_right : Option (Grid 12) := box18909_12_gram193_rightRows.map Grid.ofRows
private theorem box18909_12_gram193_right_eq : splitChild? row18909Orientation.signs box18909_12_gram193_run32 0 0 5 9 (84256902250227) true = box18909_12_gram193_right := by decide +kernel

private def box18909_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram193_left.bind (run row18909Orientation.signs 16 0x2130321021939251213032102130321063952193925353919251639021303210))).map Grid.toRows)
private def box18909_12_gram194_run0 : Option (Grid 12) := box18909_12_gram194_run0Rows.map Grid.ofRows
private theorem box18909_12_gram194_run0_eq : (box18909_12_gram193_left.bind (run row18909Orientation.signs 16 0x2130321021939251213032102130321063952193925353919251639021303210)) = box18909_12_gram194_run0 := by decide +kernel

private theorem box18909_12_gram194_run : box18909_12_gram193_left.bind (run row18909Orientation.signs 16 0x2130321021939251213032102130321063952193925353919251639021303210) = box18909_12_gram194_run0 :=
  box18909_12_gram194_run0_eq

private def box18909_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram194_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram194_left : Option (Grid 12) := box18909_12_gram194_leftRows.map Grid.ofRows
private theorem box18909_12_gram194_left_eq : splitChild? row18909Orientation.signs box18909_12_gram194_run0 0 0 1 9 (41209029912313) false = box18909_12_gram194_left := by decide +kernel

private def box18909_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram194_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram194_right : Option (Grid 12) := box18909_12_gram194_rightRows.map Grid.ofRows
private theorem box18909_12_gram194_right_eq : splitChild? row18909Orientation.signs box18909_12_gram194_run0 0 0 1 9 (41209029912313) true = box18909_12_gram194_right := by decide +kernel

private def box18909_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram194_left.bind (run row18909Orientation.signs 19 0x3120219661946192913264913291925192312130321061952193619261526532539192519231))).map Grid.toRows)
private def box18909_12_gram195_run0 : Option (Grid 12) := box18909_12_gram195_run0Rows.map Grid.ofRows
private theorem box18909_12_gram195_run0_eq : (box18909_12_gram194_left.bind (run row18909Orientation.signs 19 0x3120219661946192913264913291925192312130321061952193619261526532539192519231)) = box18909_12_gram195_run0 := by decide +kernel

private theorem box18909_12_gram195_run : box18909_12_gram194_left.bind (run row18909Orientation.signs 19 0x3120219661946192913264913291925192312130321061952193619261526532539192519231) = box18909_12_gram195_run0 :=
  box18909_12_gram195_run0_eq

def box18909_12_gram195 : Tree 12 := .close 19 0x3120219661946192913264913291925192312130321061952193619261526532539192519231
private theorem box18909_12_gram195_checked : box18909_12_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram194_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram195_run (by decide +kernel)

private def box18909_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram194_right.bind (run row18909Orientation.signs 27 0x926192312130321021966195619465326432639142519231213032104296219661946453925363926152653254915391439192513210))).map Grid.toRows)
private def box18909_12_gram196_run0 : Option (Grid 12) := box18909_12_gram196_run0Rows.map Grid.ofRows
private theorem box18909_12_gram196_run0_eq : (box18909_12_gram194_right.bind (run row18909Orientation.signs 27 0x926192312130321021966195619465326432639142519231213032104296219661946453925363926152653254915391439192513210)) = box18909_12_gram196_run0 := by decide +kernel

private theorem box18909_12_gram196_run : box18909_12_gram194_right.bind (run row18909Orientation.signs 27 0x926192312130321021966195619465326432639142519231213032104296219661946453925363926152653254915391439192513210) = box18909_12_gram196_run0 :=
  box18909_12_gram196_run0_eq

def box18909_12_gram196 : Tree 12 := .close 27 0x926192312130321021966195619465326432639142519231213032104296219661946453925363926152653254915391439192513210
private theorem box18909_12_gram196_checked : box18909_12_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram196_run (by decide +kernel)

def box18909_12_gram194 : Tree 12 := .split 16 0x2130321021939251213032102130321063952193925353919251639021303210 1 9 (41209029912313) box18909_12_gram195 box18909_12_gram196
private theorem box18909_12_gram194_checked : box18909_12_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram193_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram194_run box18909_12_gram194_left_eq box18909_12_gram194_right_eq box18909_12_gram195_checked box18909_12_gram196_checked

private def box18909_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram193_right.bind (run row18909Orientation.signs 32 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132a971a95192519231438021303210a19564932193639261526532a971a95192514051923142315031213032106395a19521935491539192519231639021303210))).map Grid.toRows)
private def box18909_12_gram197_run0 : Option (Grid 12) := box18909_12_gram197_run0Rows.map Grid.ofRows
private theorem box18909_12_gram197_run0_eq : (box18909_12_gram193_right.bind (run row18909Orientation.signs 32 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132a971a95192519231438021303210a19564932193639261526532a971a95192514051923142315031213032106395a19521935491539192519231639021303210)) = box18909_12_gram197_run0 := by decide +kernel

private def box18909_12_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram197_run0.bind (run row18909Orientation.signs 32 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132))).map Grid.toRows)
private def box18909_12_gram197_run32 : Option (Grid 12) := box18909_12_gram197_run32Rows.map Grid.ofRows
private theorem box18909_12_gram197_run32_eq : (box18909_12_gram197_run0.bind (run row18909Orientation.signs 32 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132)) = box18909_12_gram197_run32 := by decide +kernel

private def box18909_12_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram197_run32.bind (run row18909Orientation.signs 32 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132))).map Grid.toRows)
private def box18909_12_gram197_run64 : Option (Grid 12) := box18909_12_gram197_run64Rows.map Grid.ofRows
private theorem box18909_12_gram197_run64_eq : (box18909_12_gram197_run32.bind (run row18909Orientation.signs 32 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132)) = box18909_12_gram197_run64 := by decide +kernel

private def box18909_12_gram197_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram197_run64.bind (run row18909Orientation.signs 6 0x618363926132925192316321))).map Grid.toRows)
private def box18909_12_gram197_run96 : Option (Grid 12) := box18909_12_gram197_run96Rows.map Grid.ofRows
private theorem box18909_12_gram197_run96_eq : (box18909_12_gram197_run64.bind (run row18909Orientation.signs 6 0x618363926132925192316321)) = box18909_12_gram197_run96 := by decide +kernel

private theorem box18909_12_gram197_run : box18909_12_gram193_right.bind (run row18909Orientation.signs 102 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132a971a95192519231438021303210a19564932193639261526532a971a95192514051923142315031213032106395a19521935491539192519231639021303210) = box18909_12_gram197_run96 :=
  run_from_eq row18909Orientation.signs 32 70 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132a971a95192519231438021303210a19564932193639261526532a971a95192514051923142315031213032106395a19521935491539192519231639021303210 box18909_12_gram197_run0_eq (run_from_eq row18909Orientation.signs 32 38 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132 box18909_12_gram197_run32_eq (run_from_eq row18909Orientation.signs 32 6 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132 box18909_12_gram197_run64_eq (box18909_12_gram197_run96_eq)))

def box18909_12_gram197 : Tree 12 := .close 102 0x6183639261329251923163212130321086baa8b62196619486536392619265329132a6915391a9719251a84185419231a621a42121303210a495a19561947193219381436192643254329132a69154915391a291a971a951925192314321213032104296a1957193219364329132a971a9519251923142314321213032104296a19571932193639261929132a971a95192519231438021303210a19564932193639261526532a971a95192514051923142315031213032106395a19521935491539192519231639021303210
private theorem box18909_12_gram197_checked : box18909_12_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram193_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram197_run (by decide +kernel)

def box18909_12_gram193 : Tree 12 := .split 40 0x219360529251905192315021213032102193a971925121303210a1952193a9719251923121303210a19521303210219392519231213032102193a971925121303210a195659371932153539192319031 5 9 (84256902250227) box18909_12_gram194 box18909_12_gram197
private theorem box18909_12_gram193_checked : box18909_12_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram185_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram193_run box18909_12_gram193_left_eq box18909_12_gram193_right_eq box18909_12_gram194_checked box18909_12_gram197_checked

def box18909_12_gram185 : Tree 12 := .split 0 0x0 3 9 (-94839057151027) box18909_12_gram186 box18909_12_gram193
private theorem box18909_12_gram185_checked : box18909_12_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram184_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram185_run box18909_12_gram185_left_eq box18909_12_gram185_right_eq box18909_12_gram186_checked box18909_12_gram193_checked

private def box18909_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram184_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_12_gram198_run0 : Option (Grid 12) := box18909_12_gram198_run0Rows.map Grid.ofRows
private theorem box18909_12_gram198_run0_eq : (box18909_12_gram184_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_12_gram198_run0 := by decide +kernel

private theorem box18909_12_gram198_run : box18909_12_gram184_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_12_gram198_run0 :=
  box18909_12_gram198_run0_eq

private def box18909_12_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram198_run0 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18909_12_gram198_left : Option (Grid 12) := box18909_12_gram198_leftRows.map Grid.ofRows
private theorem box18909_12_gram198_left_eq : splitChild? row18909Orientation.signs box18909_12_gram198_run0 0 0 3 9 (-94839057151027) false = box18909_12_gram198_left := by decide +kernel

private def box18909_12_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram198_run0 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18909_12_gram198_right : Option (Grid 12) := box18909_12_gram198_rightRows.map Grid.ofRows
private theorem box18909_12_gram198_right_eq : splitChild? row18909Orientation.signs box18909_12_gram198_run0 0 0 3 9 (-94839057151027) true = box18909_12_gram198_right := by decide +kernel

private def box18909_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram198_left.bind (run row18909Orientation.signs 3 0x639743919031))).map Grid.toRows)
private def box18909_12_gram199_run0 : Option (Grid 12) := box18909_12_gram199_run0Rows.map Grid.ofRows
private theorem box18909_12_gram199_run0_eq : (box18909_12_gram198_left.bind (run row18909Orientation.signs 3 0x639743919031)) = box18909_12_gram199_run0 := by decide +kernel

private theorem box18909_12_gram199_run : box18909_12_gram198_left.bind (run row18909Orientation.signs 3 0x639743919031) = box18909_12_gram199_run0 :=
  box18909_12_gram199_run0_eq

private def box18909_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram199_run0 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram199_left : Option (Grid 12) := box18909_12_gram199_leftRows.map Grid.ofRows
private theorem box18909_12_gram199_left_eq : splitChild? row18909Orientation.signs box18909_12_gram199_run0 0 0 5 9 (84256902250227) false = box18909_12_gram199_left := by decide +kernel

private def box18909_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram199_run0 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram199_right : Option (Grid 12) := box18909_12_gram199_rightRows.map Grid.ofRows
private theorem box18909_12_gram199_right_eq : splitChild? row18909Orientation.signs box18909_12_gram199_run0 0 0 5 9 (84256902250227) true = box18909_12_gram199_right := by decide +kernel

private def box18909_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram199_left.bind (run row18909Orientation.signs 23 0x96416495619591656194645365326391321021966395619561946453925365324351639561526532549153916390))).map Grid.toRows)
private def box18909_12_gram200_run0 : Option (Grid 12) := box18909_12_gram200_run0Rows.map Grid.ofRows
private theorem box18909_12_gram200_run0_eq : (box18909_12_gram199_left.bind (run row18909Orientation.signs 23 0x96416495619591656194645365326391321021966395619561946453925365324351639561526532549153916390)) = box18909_12_gram200_run0 := by decide +kernel

private theorem box18909_12_gram200_run : box18909_12_gram199_left.bind (run row18909Orientation.signs 23 0x96416495619591656194645365326391321021966395619561946453925365324351639561526532549153916390) = box18909_12_gram200_run0 :=
  box18909_12_gram200_run0_eq

def box18909_12_gram200 : Tree 12 := .close 23 0x96416495619591656194645365326391321021966395619561946453925365324351639561526532549153916390
private theorem box18909_12_gram200_checked : box18909_12_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram200_run (by decide +kernel)

private def box18909_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram199_right.bind (run row18909Orientation.signs 32 0x63956194645365326395639060526532503163903210539763952153605275a150315397a19575a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195a975759375919051))).map Grid.toRows)
private def box18909_12_gram201_run0 : Option (Grid 12) := box18909_12_gram201_run0Rows.map Grid.ofRows
private theorem box18909_12_gram201_run0_eq : (box18909_12_gram199_right.bind (run row18909Orientation.signs 32 0x63956194645365326395639060526532503163903210539763952153605275a150315397a19575a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195a975759375919051)) = box18909_12_gram201_run0 := by decide +kernel

private def box18909_12_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram201_run0.bind (run row18909Orientation.signs 6 0x639561946453653263956390))).map Grid.toRows)
private def box18909_12_gram201_run32 : Option (Grid 12) := box18909_12_gram201_run32Rows.map Grid.ofRows
private theorem box18909_12_gram201_run32_eq : (box18909_12_gram201_run0.bind (run row18909Orientation.signs 6 0x639561946453653263956390)) = box18909_12_gram201_run32 := by decide +kernel

private theorem box18909_12_gram201_run : box18909_12_gram199_right.bind (run row18909Orientation.signs 38 0x63956194645365326395639060526532503163903210539763952153605275a150315397a19575a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195a975759375919051) = box18909_12_gram201_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x63956194645365326395639060526532503163903210539763952153605275a150315397a19575a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195a975759375919051 box18909_12_gram201_run0_eq (box18909_12_gram201_run32_eq)

private def box18909_12_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram201_run32 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram201_left : Option (Grid 12) := box18909_12_gram201_leftRows.map Grid.ofRows
private theorem box18909_12_gram201_left_eq : splitChild? row18909Orientation.signs box18909_12_gram201_run32 0 0 1 9 (70450766768023) false = box18909_12_gram201_left := by decide +kernel

private def box18909_12_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram201_run32 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram201_right : Option (Grid 12) := box18909_12_gram201_rightRows.map Grid.ofRows
private theorem box18909_12_gram201_right_eq : splitChild? row18909Orientation.signs box18909_12_gram201_run32 0 0 1 9 (70450766768023) true = box18909_12_gram201_right := by decide +kernel

private def box18909_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram201_left.bind (run row18909Orientation.signs 29 0x615265326591632121303210219692a563956195619465326391a291a9719261645192516395a19561956194719364536152653254916391a971))).map Grid.toRows)
private def box18909_12_gram202_run0 : Option (Grid 12) := box18909_12_gram202_run0Rows.map Grid.ofRows
private theorem box18909_12_gram202_run0_eq : (box18909_12_gram201_left.bind (run row18909Orientation.signs 29 0x615265326591632121303210219692a563956195619465326391a291a9719261645192516395a19561956194719364536152653254916391a971)) = box18909_12_gram202_run0 := by decide +kernel

private theorem box18909_12_gram202_run : box18909_12_gram201_left.bind (run row18909Orientation.signs 29 0x615265326591632121303210219692a563956195619465326391a291a9719261645192516395a19561956194719364536152653254916391a971) = box18909_12_gram202_run0 :=
  box18909_12_gram202_run0_eq

def box18909_12_gram202 : Tree 12 := .close 29 0x615265326591632121303210219692a563956195619465326391a291a9719261645192516395a19561956194719364536152653254916391a971
private theorem box18909_12_gram202_checked : box18909_12_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram201_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram202_run (by decide +kernel)

private def box18909_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram201_right.bind (run row18909Orientation.signs 11 0x60526591605150316194645361526532549163915391))).map Grid.toRows)
private def box18909_12_gram203_run0 : Option (Grid 12) := box18909_12_gram203_run0Rows.map Grid.ofRows
private theorem box18909_12_gram203_run0_eq : (box18909_12_gram201_right.bind (run row18909Orientation.signs 11 0x60526591605150316194645361526532549163915391)) = box18909_12_gram203_run0 := by decide +kernel

private theorem box18909_12_gram203_run : box18909_12_gram201_right.bind (run row18909Orientation.signs 11 0x60526591605150316194645361526532549163915391) = box18909_12_gram203_run0 :=
  box18909_12_gram203_run0_eq

def box18909_12_gram203 : Tree 12 := .close 11 0x60526591605150316194645361526532549163915391
private theorem box18909_12_gram203_checked : box18909_12_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram201_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram203_run (by decide +kernel)

def box18909_12_gram201 : Tree 12 := .split 38 0x63956194645365326395639060526532503163903210539763952153605275a150315397a19575a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195a975759375919051 1 9 (70450766768023) box18909_12_gram202 box18909_12_gram203
private theorem box18909_12_gram201_checked : box18909_12_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram201_run box18909_12_gram201_left_eq box18909_12_gram201_right_eq box18909_12_gram202_checked box18909_12_gram203_checked

def box18909_12_gram199 : Tree 12 := .split 3 0x639743919031 5 9 (84256902250227) box18909_12_gram200 box18909_12_gram201
private theorem box18909_12_gram199_checked : box18909_12_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram198_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram199_run box18909_12_gram199_left_eq box18909_12_gram199_right_eq box18909_12_gram200_checked box18909_12_gram201_checked

private def box18909_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram198_right.bind (run row18909Orientation.signs 3 0x659371936390))).map Grid.toRows)
private def box18909_12_gram204_run0 : Option (Grid 12) := box18909_12_gram204_run0Rows.map Grid.ofRows
private theorem box18909_12_gram204_run0_eq : (box18909_12_gram198_right.bind (run row18909Orientation.signs 3 0x659371936390)) = box18909_12_gram204_run0 := by decide +kernel

private theorem box18909_12_gram204_run : box18909_12_gram198_right.bind (run row18909Orientation.signs 3 0x659371936390) = box18909_12_gram204_run0 :=
  box18909_12_gram204_run0_eq

private def box18909_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram204_run0 0 0 5 9 (84256902250227) false).map Grid.toRows)
private def box18909_12_gram204_left : Option (Grid 12) := box18909_12_gram204_leftRows.map Grid.ofRows
private theorem box18909_12_gram204_left_eq : splitChild? row18909Orientation.signs box18909_12_gram204_run0 0 0 5 9 (84256902250227) false = box18909_12_gram204_left := by decide +kernel

private def box18909_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram204_run0 0 0 5 9 (84256902250227) true).map Grid.toRows)
private def box18909_12_gram204_right : Option (Grid 12) := box18909_12_gram204_rightRows.map Grid.ofRows
private theorem box18909_12_gram204_right_eq : splitChild? row18909Orientation.signs box18909_12_gram204_run0 0 0 5 9 (84256902250227) true = box18909_12_gram204_right := by decide +kernel

private def box18909_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram204_left.bind (run row18909Orientation.signs 19 0xa195a971a195a971a195a971a195a971a195a971a195a971a195653263906395439554919051))).map Grid.toRows)
private def box18909_12_gram205_run0 : Option (Grid 12) := box18909_12_gram205_run0Rows.map Grid.ofRows
private theorem box18909_12_gram205_run0_eq : (box18909_12_gram204_left.bind (run row18909Orientation.signs 19 0xa195a971a195a971a195a971a195a971a195a971a195a971a195653263906395439554919051)) = box18909_12_gram205_run0 := by decide +kernel

private theorem box18909_12_gram205_run : box18909_12_gram204_left.bind (run row18909Orientation.signs 19 0xa195a971a195a971a195a971a195a971a195a971a195a971a195653263906395439554919051) = box18909_12_gram205_run0 :=
  box18909_12_gram205_run0_eq

private def box18909_12_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram205_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram205_left : Option (Grid 12) := box18909_12_gram205_leftRows.map Grid.ofRows
private theorem box18909_12_gram205_left_eq : splitChild? row18909Orientation.signs box18909_12_gram205_run0 0 0 1 9 (70450766768023) false = box18909_12_gram205_left := by decide +kernel

private def box18909_12_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram205_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram205_right : Option (Grid 12) := box18909_12_gram205_rightRows.map Grid.ofRows
private theorem box18909_12_gram205_right_eq : splitChild? row18909Orientation.signs box18909_12_gram205_run0 0 0 1 9 (70450766768023) true = box18909_12_gram205_right := by decide +kernel

private def box18909_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram205_left.bind (run row18909Orientation.signs 32 0x219661956194645392536532639192612130321021966395619561949253653264a1a691a4916391a97121303210a19561946453215361526532a971925153416390a4956395a1957193549153914391a9719031))).map Grid.toRows)
private def box18909_12_gram206_run0 : Option (Grid 12) := box18909_12_gram206_run0Rows.map Grid.ofRows
private theorem box18909_12_gram206_run0_eq : (box18909_12_gram205_left.bind (run row18909Orientation.signs 32 0x219661956194645392536532639192612130321021966395619561949253653264a1a691a4916391a97121303210a19561946453215361526532a971925153416390a4956395a1957193549153914391a9719031)) = box18909_12_gram206_run0 := by decide +kernel

private def box18909_12_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram206_run0.bind (run row18909Orientation.signs 10 0x2196619561946453925365326391926121303210))).map Grid.toRows)
private def box18909_12_gram206_run32 : Option (Grid 12) := box18909_12_gram206_run32Rows.map Grid.ofRows
private theorem box18909_12_gram206_run32_eq : (box18909_12_gram206_run0.bind (run row18909Orientation.signs 10 0x2196619561946453925365326391926121303210)) = box18909_12_gram206_run32 := by decide +kernel

private theorem box18909_12_gram206_run : box18909_12_gram205_left.bind (run row18909Orientation.signs 42 0x219661956194645392536532639192612130321021966395619561949253653264a1a691a4916391a97121303210a19561946453215361526532a971925153416390a4956395a1957193549153914391a9719031) = box18909_12_gram206_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x219661956194645392536532639192612130321021966395619561949253653264a1a691a4916391a97121303210a19561946453215361526532a971925153416390a4956395a1957193549153914391a9719031 box18909_12_gram206_run0_eq (box18909_12_gram206_run32_eq)

def box18909_12_gram206 : Tree 12 := .close 42 0x219661956194645392536532639192612130321021966395619561949253653264a1a691a4916391a97121303210a19561946453215361526532a971925153416390a4956395a1957193549153914391a9719031
private theorem box18909_12_gram206_checked : box18909_12_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram205_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram206_run (by decide +kernel)

private def box18909_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram205_right.bind (run row18909Orientation.signs 18 0x312021966195619464539253615265326391639032106194645321535491539143919051))).map Grid.toRows)
private def box18909_12_gram207_run0 : Option (Grid 12) := box18909_12_gram207_run0Rows.map Grid.ofRows
private theorem box18909_12_gram207_run0_eq : (box18909_12_gram205_right.bind (run row18909Orientation.signs 18 0x312021966195619464539253615265326391639032106194645321535491539143919051)) = box18909_12_gram207_run0 := by decide +kernel

private theorem box18909_12_gram207_run : box18909_12_gram205_right.bind (run row18909Orientation.signs 18 0x312021966195619464539253615265326391639032106194645321535491539143919051) = box18909_12_gram207_run0 :=
  box18909_12_gram207_run0_eq

def box18909_12_gram207 : Tree 12 := .close 18 0x312021966195619464539253615265326391639032106194645321535491539143919051
private theorem box18909_12_gram207_checked : box18909_12_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram205_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram207_run (by decide +kernel)

def box18909_12_gram205 : Tree 12 := .split 19 0xa195a971a195a971a195a971a195a971a195a971a195a971a195653263906395439554919051 1 9 (70450766768023) box18909_12_gram206 box18909_12_gram207
private theorem box18909_12_gram205_checked : box18909_12_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram204_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram205_run box18909_12_gram205_left_eq box18909_12_gram205_right_eq box18909_12_gram206_checked box18909_12_gram207_checked

private def box18909_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram204_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051))).map Grid.toRows)
private def box18909_12_gram208_run0 : Option (Grid 12) := box18909_12_gram208_run0Rows.map Grid.ofRows
private theorem box18909_12_gram208_run0_eq : (box18909_12_gram204_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051)) = box18909_12_gram208_run0 := by decide +kernel

private theorem box18909_12_gram208_run : box18909_12_gram204_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051) = box18909_12_gram208_run0 :=
  box18909_12_gram208_run0_eq

private def box18909_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram208_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram208_left : Option (Grid 12) := box18909_12_gram208_leftRows.map Grid.ofRows
private theorem box18909_12_gram208_left_eq : splitChild? row18909Orientation.signs box18909_12_gram208_run0 0 0 1 9 (70450766768023) false = box18909_12_gram208_left := by decide +kernel

private def box18909_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram208_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram208_right : Option (Grid 12) := box18909_12_gram208_rightRows.map Grid.ofRows
private theorem box18909_12_gram208_right_eq : splitChild? row18909Orientation.signs box18909_12_gram208_run0 0 0 1 9 (70450766768023) true = box18909_12_gram208_right := by decide +kernel

private def box18909_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram208_left.bind (run row18909Orientation.signs 32 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a97192614231213032104296219692a5a19561946152653264a172a1a691a49174914391a291a971a45143516390213032106497a195619571932153615265327691749154915391a97192519031))).map Grid.toRows)
private def box18909_12_gram209_run0 : Option (Grid 12) := box18909_12_gram209_run0Rows.map Grid.ofRows
private theorem box18909_12_gram209_run0_eq : (box18909_12_gram208_left.bind (run row18909Orientation.signs 32 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a97192614231213032104296219692a5a19561946152653264a172a1a691a49174914391a291a971a45143516390213032106497a195619571932153615265327691749154915391a97192519031)) = box18909_12_gram209_run0 := by decide +kernel

private def box18909_12_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram209_run0.bind (run row18909Orientation.signs 25 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a971926142312130321042962196))).map Grid.toRows)
private def box18909_12_gram209_run32 : Option (Grid 12) := box18909_12_gram209_run32Rows.map Grid.ofRows
private theorem box18909_12_gram209_run32_eq : (box18909_12_gram209_run0.bind (run row18909Orientation.signs 25 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a971926142312130321042962196)) = box18909_12_gram209_run32 := by decide +kernel

private theorem box18909_12_gram209_run : box18909_12_gram208_left.bind (run row18909Orientation.signs 57 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a97192614231213032104296219692a5a19561946152653264a172a1a691a49174914391a291a971a45143516390213032106497a195619571932153615265327691749154915391a97192519031) = box18909_12_gram209_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a97192614231213032104296219692a5a19561946152653264a172a1a691a49174914391a291a971a45143516390213032106497a195619571932153615265327691749154915391a97192519031 box18909_12_gram209_run0_eq (box18909_12_gram209_run32_eq)

def box18909_12_gram209 : Tree 12 := .close 57 0x615265326591632121303210219692a56395619561946472653272a176916391a2917291a97192614231213032104296219692a5a19561946152653264a172a1a691a49174914391a291a971a45143516390213032106497a195619571932153615265327691749154915391a97192519031
private theorem box18909_12_gram209_checked : box18909_12_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram209_run (by decide +kernel)

private def box18909_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram208_right.bind (run row18909Orientation.signs 27 0x653265916321213032102196639561956194645365326391639561946453925365326391534163906194645354915391439190519031))).map Grid.toRows)
private def box18909_12_gram210_run0 : Option (Grid 12) := box18909_12_gram210_run0Rows.map Grid.ofRows
private theorem box18909_12_gram210_run0_eq : (box18909_12_gram208_right.bind (run row18909Orientation.signs 27 0x653265916321213032102196639561956194645365326391639561946453925365326391534163906194645354915391439190519031)) = box18909_12_gram210_run0 := by decide +kernel

private theorem box18909_12_gram210_run : box18909_12_gram208_right.bind (run row18909Orientation.signs 27 0x653265916321213032102196639561956194645365326391639561946453925365326391534163906194645354915391439190519031) = box18909_12_gram210_run0 :=
  box18909_12_gram210_run0_eq

def box18909_12_gram210 : Tree 12 := .close 27 0x653265916321213032102196639561956194645365326391639561946453925365326391534163906194645354915391439190519031
private theorem box18909_12_gram210_checked : box18909_12_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram208_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram210_run (by decide +kernel)

def box18909_12_gram208 : Tree 12 := .split 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051 1 9 (70450766768023) box18909_12_gram209 box18909_12_gram210
private theorem box18909_12_gram208_checked : box18909_12_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram204_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram208_run box18909_12_gram208_left_eq box18909_12_gram208_right_eq box18909_12_gram209_checked box18909_12_gram210_checked

def box18909_12_gram204 : Tree 12 := .split 3 0x659371936390 5 9 (84256902250227) box18909_12_gram205 box18909_12_gram208
private theorem box18909_12_gram204_checked : box18909_12_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram198_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram204_run box18909_12_gram204_left_eq box18909_12_gram204_right_eq box18909_12_gram205_checked box18909_12_gram208_checked

def box18909_12_gram198 : Tree 12 := .split 3 0x435154919051 3 9 (-94839057151027) box18909_12_gram199 box18909_12_gram204
private theorem box18909_12_gram198_checked : box18909_12_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram184_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram198_run box18909_12_gram198_left_eq box18909_12_gram198_right_eq box18909_12_gram199_checked box18909_12_gram204_checked

def box18909_12_gram184 : Tree 12 := .split 1 0x9051 1 9 (55829898340168) box18909_12_gram185 box18909_12_gram198
theorem box18909_12_gram184_checked : box18909_12_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram183_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram184_run box18909_12_gram184_left_eq box18909_12_gram184_right_eq box18909_12_gram185_checked box18909_12_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
