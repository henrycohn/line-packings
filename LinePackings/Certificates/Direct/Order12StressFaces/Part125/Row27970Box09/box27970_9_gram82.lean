module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_9_gram82_run : box27970_9_gram66_right.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram66_right :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram66_right

private def box27970_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram66_right 0 0 1 11 (90892233129131) false).map Grid.toRows)
private def box27970_9_gram82_left : Option (Grid 12) := box27970_9_gram82_leftRows.map Grid.ofRows
private theorem box27970_9_gram82_left_eq : splitChild? row27970Orientation.signs box27970_9_gram66_right 0 0 1 11 (90892233129131) false = box27970_9_gram82_left := by decide +kernel

private def box27970_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram66_right 0 0 1 11 (90892233129131) true).map Grid.toRows)
private def box27970_9_gram82_right : Option (Grid 12) := box27970_9_gram82_rightRows.map Grid.ofRows
private theorem box27970_9_gram82_right_eq : splitChild? row27970Orientation.signs box27970_9_gram66_right 0 0 1 11 (90892233129131) true = box27970_9_gram82_right := by decide +kernel

private def box27970_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram82_left.bind (run row27970Orientation.signs 11 0x321075b4b78121b071b4b274b781b031b04343b1b451))).map Grid.toRows)
private def box27970_9_gram83_run0 : Option (Grid 12) := box27970_9_gram83_run0Rows.map Grid.ofRows
private theorem box27970_9_gram83_run0_eq : (box27970_9_gram82_left.bind (run row27970Orientation.signs 11 0x321075b4b78121b071b4b274b781b031b04343b1b451)) = box27970_9_gram83_run0 := by decide +kernel

private theorem box27970_9_gram83_run : box27970_9_gram82_left.bind (run row27970Orientation.signs 11 0x321075b4b78121b071b4b274b781b031b04343b1b451) = box27970_9_gram83_run0 :=
  box27970_9_gram83_run0_eq

private def box27970_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram83_run0 0 0 3 11 (-80868917907517) false).map Grid.toRows)
private def box27970_9_gram83_left : Option (Grid 12) := box27970_9_gram83_leftRows.map Grid.ofRows
private theorem box27970_9_gram83_left_eq : splitChild? row27970Orientation.signs box27970_9_gram83_run0 0 0 3 11 (-80868917907517) false = box27970_9_gram83_left := by decide +kernel

private def box27970_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram83_run0 0 0 3 11 (-80868917907517) true).map Grid.toRows)
private def box27970_9_gram83_right : Option (Grid 12) := box27970_9_gram83_rightRows.map Grid.ofRows
private theorem box27970_9_gram83_right_eq : splitChild? row27970Orientation.signs box27970_9_gram83_run0 0 0 3 11 (-80868917907517) true = box27970_9_gram83_right := by decide +kernel

private def box27970_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram83_left.bind (run row27970Orientation.signs 32 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1b781b281827152b021b03210b2a68193a25352b152b021b03210b2a691b3a253ba4352b1527121b091b8a39596b498b395b385b394b381b353b143b150b1b031))).map Grid.toRows)
private def box27970_9_gram84_run0 : Option (Grid 12) := box27970_9_gram84_run0Rows.map Grid.ofRows
private theorem box27970_9_gram84_run0_eq : (box27970_9_gram83_left.bind (run row27970Orientation.signs 32 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1b781b281827152b021b03210b2a68193a25352b152b021b03210b2a691b3a253ba4352b1527121b091b8a39596b498b395b385b394b381b353b143b150b1b031)) = box27970_9_gram84_run0 := by decide +kernel

private def box27970_9_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram84_run0.bind (run row27970Orientation.signs 31 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1))).map Grid.toRows)
private def box27970_9_gram84_run32 : Option (Grid 12) := box27970_9_gram84_run32Rows.map Grid.ofRows
private theorem box27970_9_gram84_run32_eq : (box27970_9_gram84_run0.bind (run row27970Orientation.signs 31 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1)) = box27970_9_gram84_run32 := by decide +kernel

private theorem box27970_9_gram84_run : box27970_9_gram83_left.bind (run row27970Orientation.signs 63 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1b781b281827152b021b03210b2a68193a25352b152b021b03210b2a691b3a253ba4352b1527121b091b8a39596b498b395b385b394b381b353b143b150b1b031) = box27970_9_gram84_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1b781b281827152b021b03210b2a68193a25352b152b021b03210b2a691b3a253ba4352b1527121b091b8a39596b498b395b385b394b381b353b143b150b1b031 box27970_9_gram84_run0_eq (box27970_9_gram84_run32_eq)

def box27970_9_gram84 : Tree 12 := .close 63 0xa983a862a852a35282b152b1827121303210a8b932b952a95297a2b692b6b2a69283a253ba6275b182b152b132b1b281827121b0321097b8b2a6a25352b1b781b281827152b021b03210b2a68193a25352b152b021b03210b2a691b3a253ba4352b1527121b091b8a39596b498b395b385b394b381b353b143b150b1b031
private theorem box27970_9_gram84_checked : box27970_9_gram84.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram83_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram84_run (by decide +kernel)

private def box27970_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram83_right.bind (run row27970Orientation.signs 32 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba4332b1b7813210a3b9a2b6b2a68193a253ba4332b152b021b03210a3b9b2a691b3a253ba43527121b0b210521091b8a39598b395b381b3504353b143b150b1b031))).map Grid.toRows)
private def box27970_9_gram85_run0 : Option (Grid 12) := box27970_9_gram85_run0Rows.map Grid.ofRows
private theorem box27970_9_gram85_run0_eq : (box27970_9_gram83_right.bind (run row27970Orientation.signs 32 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba4332b1b7813210a3b9a2b6b2a68193a253ba4332b152b021b03210a3b9b2a691b3a253ba43527121b0b210521091b8a39598b395b381b3504353b143b150b1b031)) = box27970_9_gram85_run0 := by decide +kernel

private def box27970_9_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram85_run0.bind (run row27970Orientation.signs 14 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba43))).map Grid.toRows)
private def box27970_9_gram85_run32 : Option (Grid 12) := box27970_9_gram85_run32Rows.map Grid.ofRows
private theorem box27970_9_gram85_run32_eq : (box27970_9_gram85_run0.bind (run row27970Orientation.signs 14 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba43)) = box27970_9_gram85_run32 := by decide +kernel

private theorem box27970_9_gram85_run : box27970_9_gram83_right.bind (run row27970Orientation.signs 46 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba4332b1b7813210a3b9a2b6b2a68193a253ba4332b152b021b03210a3b9b2a691b3a253ba43527121b0b210521091b8a39598b395b381b3504353b143b150b1b031) = box27970_9_gram85_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba4332b1b7813210a3b9a2b6b2a68193a253ba4332b152b021b03210a3b9b2a691b3a253ba43527121b0b210521091b8a39598b395b381b3504353b143b150b1b031 box27970_9_gram85_run0_eq (box27970_9_gram85_run32_eq)

def box27970_9_gram85 : Tree 12 := .close 46 0xb18381b2b182b17282b1b281827121303210b2a621b3ba53a253ba4332b1b7813210a3b9a2b6b2a68193a253ba4332b152b021b03210a3b9b2a691b3a253ba43527121b0b210521091b8a39598b395b381b3504353b143b150b1b031
private theorem box27970_9_gram85_checked : box27970_9_gram85.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram83_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram85_run (by decide +kernel)

def box27970_9_gram83 : Tree 12 := .split 11 0x321075b4b78121b071b4b274b781b031b04343b1b451 3 11 (-80868917907517) box27970_9_gram84 box27970_9_gram85
private theorem box27970_9_gram83_checked : box27970_9_gram83.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram83_run box27970_9_gram83_left_eq box27970_9_gram83_right_eq box27970_9_gram84_checked box27970_9_gram85_checked

private def box27970_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram82_right.bind (run row27970Orientation.signs 5 0xb04343b885b475b4b451))).map Grid.toRows)
private def box27970_9_gram86_run0 : Option (Grid 12) := box27970_9_gram86_run0Rows.map Grid.ofRows
private theorem box27970_9_gram86_run0_eq : (box27970_9_gram82_right.bind (run row27970Orientation.signs 5 0xb04343b885b475b4b451)) = box27970_9_gram86_run0 := by decide +kernel

private theorem box27970_9_gram86_run : box27970_9_gram82_right.bind (run row27970Orientation.signs 5 0xb04343b885b475b4b451) = box27970_9_gram86_run0 :=
  box27970_9_gram86_run0_eq

private def box27970_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram86_run0 0 0 3 11 (-80868917907517) false).map Grid.toRows)
private def box27970_9_gram86_left : Option (Grid 12) := box27970_9_gram86_leftRows.map Grid.ofRows
private theorem box27970_9_gram86_left_eq : splitChild? row27970Orientation.signs box27970_9_gram86_run0 0 0 3 11 (-80868917907517) false = box27970_9_gram86_left := by decide +kernel

private def box27970_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram86_run0 0 0 3 11 (-80868917907517) true).map Grid.toRows)
private def box27970_9_gram86_right : Option (Grid 12) := box27970_9_gram86_rightRows.map Grid.ofRows
private theorem box27970_9_gram86_right_eq : splitChild? row27970Orientation.signs box27970_9_gram86_run0 0 0 3 11 (-80868917907517) true = box27970_9_gram86_right := by decide +kernel

private def box27970_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram86_left.bind (run row27970Orientation.signs 31 0x5274b7817541a39571b495b3b781b451534197b843b871b4b15443b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15498b391b3))).map Grid.toRows)
private def box27970_9_gram87_run0 : Option (Grid 12) := box27970_9_gram87_run0Rows.map Grid.ofRows
private theorem box27970_9_gram87_run0_eq : (box27970_9_gram86_left.bind (run row27970Orientation.signs 31 0x5274b7817541a39571b495b3b781b451534197b843b871b4b15443b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15498b391b3)) = box27970_9_gram87_run0 := by decide +kernel

private theorem box27970_9_gram87_run : box27970_9_gram86_left.bind (run row27970Orientation.signs 31 0x5274b7817541a39571b495b3b781b451534197b843b871b4b15443b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15498b391b3) = box27970_9_gram87_run0 :=
  box27970_9_gram87_run0_eq

private def box27970_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram87_run0 0 0 1 11 (101446696575520) false).map Grid.toRows)
private def box27970_9_gram87_left : Option (Grid 12) := box27970_9_gram87_leftRows.map Grid.ofRows
private theorem box27970_9_gram87_left_eq : splitChild? row27970Orientation.signs box27970_9_gram87_run0 0 0 1 11 (101446696575520) false = box27970_9_gram87_left := by decide +kernel

private def box27970_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram87_run0 0 0 1 11 (101446696575520) true).map Grid.toRows)
private def box27970_9_gram87_right : Option (Grid 12) := box27970_9_gram87_rightRows.map Grid.ofRows
private theorem box27970_9_gram87_right_eq : splitChild? row27970Orientation.signs box27970_9_gram87_run0 0 0 1 11 (101446696575520) true = box27970_9_gram87_right := by decide +kernel

private def box27970_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram87_left.bind (run row27970Orientation.signs 32 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b78192818271b7417541534152b021b03270a8b994b873b891b892b7b2a6a39585b471b470b4705495b381b3ba53a25384b153b143b152b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_9_gram88_run0 : Option (Grid 12) := box27970_9_gram88_run0Rows.map Grid.ofRows
private theorem box27970_9_gram88_run0_eq : (box27970_9_gram87_left.bind (run row27970Orientation.signs 32 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b78192818271b7417541534152b021b03270a8b994b873b891b892b7b2a6a39585b471b470b4705495b381b3ba53a25384b153b143b152b150b140b1b451b741b031)) = box27970_9_gram88_run0 := by decide +kernel

private def box27970_9_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram88_run0.bind (run row27970Orientation.signs 32 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b781))).map Grid.toRows)
private def box27970_9_gram88_run32 : Option (Grid 12) := box27970_9_gram88_run32Rows.map Grid.ofRows
private theorem box27970_9_gram88_run32_eq : (box27970_9_gram88_run0.bind (run row27970Orientation.signs 32 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b781)) = box27970_9_gram88_run32 := by decide +kernel

private def box27970_9_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram88_run32.bind (run row27970Orientation.signs 3 0x21a992b8a2b6))).map Grid.toRows)
private def box27970_9_gram88_run64 : Option (Grid 12) := box27970_9_gram88_run64Rows.map Grid.ofRows
private theorem box27970_9_gram88_run64_eq : (box27970_9_gram88_run32.bind (run row27970Orientation.signs 3 0x21a992b8a2b6)) = box27970_9_gram88_run64 := by decide +kernel

private theorem box27970_9_gram88_run : box27970_9_gram87_left.bind (run row27970Orientation.signs 67 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b78192818271b7417541534152b021b03270a8b994b873b891b892b7b2a6a39585b471b470b4705495b381b3ba53a25384b153b143b152b150b140b1b451b741b031) = box27970_9_gram88_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b78192818271b7417541534152b021b03270a8b994b873b891b892b7b2a6a39585b471b470b4705495b381b3ba53a25384b153b143b152b150b140b1b451b741b031 box27970_9_gram88_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b781 box27970_9_gram88_run32_eq (box27970_9_gram88_run64_eq))

def box27970_9_gram88 : Tree 12 := .close 67 0x21a992b8a2b692b6b2a682a6a295a1b45274ba53ba62a85252b142b1a281b2719271827142b021b0a8b997b85287b2a692a6a39596b471b4a18495b385b3ba53a25352b1b78192818271b7417541534152b021b03270a8b994b873b891b892b7b2a6a39585b471b470b4705495b381b3ba53a25384b153b143b152b150b140b1b451b741b031
private theorem box27970_9_gram88_checked : box27970_9_gram88.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram87_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram88_run (by decide +kernel)

private def box27970_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram87_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_9_gram89_run0 : Option (Grid 12) := box27970_9_gram89_run0Rows.map Grid.ofRows
private theorem box27970_9_gram89_run0_eq : (box27970_9_gram87_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_9_gram89_run0 := by decide +kernel

private theorem box27970_9_gram89_run : box27970_9_gram87_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_9_gram89_run0 :=
  box27970_9_gram89_run0_eq

def box27970_9_gram89 : Tree 12 := .close 1 0x41b5
private theorem box27970_9_gram89_checked : box27970_9_gram89.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram87_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram89_run (by decide +kernel)

def box27970_9_gram87 : Tree 12 := .split 31 0x5274b7817541a39571b495b3b781b451534197b843b871b4b15443b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15498b391b3 1 11 (101446696575520) box27970_9_gram88 box27970_9_gram89
private theorem box27970_9_gram87_checked : box27970_9_gram87.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram86_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram87_run box27970_9_gram87_left_eq box27970_9_gram87_right_eq box27970_9_gram88_checked box27970_9_gram89_checked

private def box27970_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram86_right.bind (run row27970Orientation.signs 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271b45175415341b03132105287a39571b45274b15495b385b343b1b7818271b4517541534142b021b071b4b274b15443b140b1b781b451b03171b4b15498b3b781))).map Grid.toRows)
private def box27970_9_gram90_run0 : Option (Grid 12) := box27970_9_gram90_run0Rows.map Grid.ofRows
private theorem box27970_9_gram90_run0_eq : (box27970_9_gram86_right.bind (run row27970Orientation.signs 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271b45175415341b03132105287a39571b45274b15495b385b343b1b7818271b4517541534142b021b071b4b274b15443b140b1b781b451b03171b4b15498b3b781)) = box27970_9_gram90_run0 := by decide +kernel

private def box27970_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram90_run0.bind (run row27970Orientation.signs 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271))).map Grid.toRows)
private def box27970_9_gram90_run32 : Option (Grid 12) := box27970_9_gram90_run32Rows.map Grid.ofRows
private theorem box27970_9_gram90_run32_eq : (box27970_9_gram90_run0.bind (run row27970Orientation.signs 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271)) = box27970_9_gram90_run32 := by decide +kernel

private def box27970_9_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram90_run32.bind (run row27970Orientation.signs 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b3))).map Grid.toRows)
private def box27970_9_gram90_run64 : Option (Grid 12) := box27970_9_gram90_run64Rows.map Grid.ofRows
private theorem box27970_9_gram90_run64_eq : (box27970_9_gram90_run32.bind (run row27970Orientation.signs 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b3)) = box27970_9_gram90_run64 := by decide +kernel

private theorem box27970_9_gram90_run : box27970_9_gram86_right.bind (run row27970Orientation.signs 96 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271b45175415341b03132105287a39571b45274b15495b385b343b1b7818271b4517541534142b021b071b4b274b15443b140b1b781b451b03171b4b15498b3b781) = box27970_9_gram90_run64 :=
  run_from_eq row27970Orientation.signs 32 64 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271b45175415341b03132105287a39571b45274b15495b385b343b1b7818271b4517541534142b021b071b4b274b15443b140b1b781b451b03171b4b15498b3b781 box27970_9_gram90_run0_eq (run_from_eq row27970Orientation.signs 32 32 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271 box27970_9_gram90_run32_eq (box27970_9_gram90_run64_eq))

private def box27970_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram90_run64 0 0 1 11 (101446696575520) false).map Grid.toRows)
private def box27970_9_gram90_left : Option (Grid 12) := box27970_9_gram90_leftRows.map Grid.ofRows
private theorem box27970_9_gram90_left_eq : splitChild? row27970Orientation.signs box27970_9_gram90_run64 0 0 1 11 (101446696575520) false = box27970_9_gram90_left := by decide +kernel

private def box27970_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram90_run64 0 0 1 11 (101446696575520) true).map Grid.toRows)
private def box27970_9_gram90_right : Option (Grid 12) := box27970_9_gram90_rightRows.map Grid.ofRows
private theorem box27970_9_gram90_right_eq : splitChild? row27970Orientation.signs box27970_9_gram90_run64 0 0 1 11 (101446696575520) true = box27970_9_gram90_right := by decide +kernel

private def box27970_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram90_left.bind (run row27970Orientation.signs 24 0xba62b281a281827121b0ba40a8b9a0b6b2a6a095a18495b381b3ba539053ba4384b153b143b160b150b140b1b451b031))).map Grid.toRows)
private def box27970_9_gram91_run0 : Option (Grid 12) := box27970_9_gram91_run0Rows.map Grid.ofRows
private theorem box27970_9_gram91_run0_eq : (box27970_9_gram90_left.bind (run row27970Orientation.signs 24 0xba62b281a281827121b0ba40a8b9a0b6b2a6a095a18495b381b3ba539053ba4384b153b143b160b150b140b1b451b031)) = box27970_9_gram91_run0 := by decide +kernel

private theorem box27970_9_gram91_run : box27970_9_gram90_left.bind (run row27970Orientation.signs 24 0xba62b281a281827121b0ba40a8b9a0b6b2a6a095a18495b381b3ba539053ba4384b153b143b160b150b140b1b451b031) = box27970_9_gram91_run0 :=
  box27970_9_gram91_run0_eq

def box27970_9_gram91 : Tree 12 := .close 24 0xba62b281a281827121b0ba40a8b9a0b6b2a6a095a18495b381b3ba539053ba4384b153b143b160b150b140b1b451b031
private theorem box27970_9_gram91_checked : box27970_9_gram91.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram90_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram91_run (by decide +kernel)

private def box27970_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram90_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_9_gram92_run0 : Option (Grid 12) := box27970_9_gram92_run0Rows.map Grid.ofRows
private theorem box27970_9_gram92_run0_eq : (box27970_9_gram90_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_9_gram92_run0 := by decide +kernel

private theorem box27970_9_gram92_run : box27970_9_gram90_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_9_gram92_run0 :=
  box27970_9_gram92_run0_eq

def box27970_9_gram92 : Tree 12 := .close 1 0x41b5
private theorem box27970_9_gram92_checked : box27970_9_gram92.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram90_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram92_run (by decide +kernel)

def box27970_9_gram90 : Tree 12 := .split 96 0x82a6a25352b13210a8b9a39595b3ba53534121b0b2a6a395a25343b152b1b45121b0b2a6b15495b3ba53a253b4515341b031321061b85287a395b15495b385b343b18271b45121b0b2a66184b154ba53a253b4515341b03132105274b154b451754142b021b05287b2a6a39571b4b15495b3ba53a25384b143b140b1b7818271b45175415341b03132105287a39571b45274b15495b385b343b1b7818271b4517541534142b021b071b4b274b15443b140b1b781b451b03171b4b15498b3b781 1 11 (101446696575520) box27970_9_gram91 box27970_9_gram92
private theorem box27970_9_gram90_checked : box27970_9_gram90.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram90_run box27970_9_gram90_left_eq box27970_9_gram90_right_eq box27970_9_gram91_checked box27970_9_gram92_checked

def box27970_9_gram86 : Tree 12 := .split 5 0xb04343b885b475b4b451 3 11 (-80868917907517) box27970_9_gram87 box27970_9_gram90
private theorem box27970_9_gram86_checked : box27970_9_gram86.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram86_run box27970_9_gram86_left_eq box27970_9_gram86_right_eq box27970_9_gram87_checked box27970_9_gram90_checked

def box27970_9_gram82 : Tree 12 := .split 0 0x0 1 11 (90892233129131) box27970_9_gram83 box27970_9_gram86
theorem box27970_9_gram82_checked : box27970_9_gram82.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram82_run box27970_9_gram82_left_eq box27970_9_gram82_right_eq box27970_9_gram83_checked box27970_9_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
