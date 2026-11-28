module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram53_right.bind (run row27970Orientation.signs 15 0xb39898b3b39898b3b39898b3b39898b38593b093b39898b363b8b39898b3))).map Grid.toRows)
private def box27970_10_gram101_run0 : Option (Grid 12) := box27970_10_gram101_run0Rows.map Grid.ofRows
private theorem box27970_10_gram101_run0_eq : (box27970_10_gram53_right.bind (run row27970Orientation.signs 15 0xb39898b3b39898b3b39898b3b39898b38593b093b39898b363b8b39898b3)) = box27970_10_gram101_run0 := by decide +kernel

private theorem box27970_10_gram101_run : box27970_10_gram53_right.bind (run row27970Orientation.signs 15 0xb39898b3b39898b3b39898b3b39898b38593b093b39898b363b8b39898b3) = box27970_10_gram101_run0 :=
  box27970_10_gram101_run0_eq

private def box27970_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram101_run0 0 0 1 11 (68964585593736) false).map Grid.toRows)
private def box27970_10_gram101_left : Option (Grid 12) := box27970_10_gram101_leftRows.map Grid.ofRows
private theorem box27970_10_gram101_left_eq : splitChild? row27970Orientation.signs box27970_10_gram101_run0 0 0 1 11 (68964585593736) false = box27970_10_gram101_left := by decide +kernel

private def box27970_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram101_run0 0 0 1 11 (68964585593736) true).map Grid.toRows)
private def box27970_10_gram101_right : Option (Grid 12) := box27970_10_gram101_rightRows.map Grid.ofRows
private theorem box27970_10_gram101_right_eq : splitChild? row27970Orientation.signs box27970_10_gram101_run0 0 0 1 11 (68964585593736) true = box27970_10_gram101_right := by decide +kernel

private def box27970_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram101_left.bind (run row27970Orientation.signs 32 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210a8b9b39871b498b391b38193ba53b45343b1b7812180b39898b382b391b380b38193b45343b143913210b39898b391b321b0b21091b8b39898b361b3b451b031))).map Grid.toRows)
private def box27970_10_gram102_run0 : Option (Grid 12) := box27970_10_gram102_run0Rows.map Grid.ofRows
private theorem box27970_10_gram102_run0_eq : (box27970_10_gram101_left.bind (run row27970Orientation.signs 32 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210a8b9b39871b498b391b38193ba53b45343b1b7812180b39898b382b391b380b38193b45343b143913210b39898b391b321b0b21091b8b39898b361b3b451b031)) = box27970_10_gram102_run0 := by decide +kernel

private def box27970_10_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram102_run0.bind (run row27970Orientation.signs 32 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210))).map Grid.toRows)
private def box27970_10_gram102_run32 : Option (Grid 12) := box27970_10_gram102_run32Rows.map Grid.ofRows
private theorem box27970_10_gram102_run32_eq : (box27970_10_gram102_run0.bind (run row27970Orientation.signs 32 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210)) = box27970_10_gram102_run32 := by decide +kernel

private def box27970_10_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram102_run32.bind (run row27970Orientation.signs 32 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b7818271))).map Grid.toRows)
private def box27970_10_gram102_run64 : Option (Grid 12) := box27970_10_gram102_run64Rows.map Grid.ofRows
private theorem box27970_10_gram102_run64_eq : (box27970_10_gram102_run32.bind (run row27970Orientation.signs 32 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b7818271)) = box27970_10_gram102_run64 := by decide +kernel

private def box27970_10_gram102_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram102_run64.bind (run row27970Orientation.signs 5 0xa395a19571b495b391b3))).map Grid.toRows)
private def box27970_10_gram102_run96 : Option (Grid 12) := box27970_10_gram102_run96Rows.map Grid.ofRows
private theorem box27970_10_gram102_run96_eq : (box27970_10_gram102_run64.bind (run row27970Orientation.signs 5 0xa395a19571b495b391b3)) = box27970_10_gram102_run96 := by decide +kernel

private theorem box27970_10_gram102_run : box27970_10_gram101_left.bind (run row27970Orientation.signs 101 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210a8b9b39871b498b391b38193ba53b45343b1b7812180b39898b382b391b380b38193b45343b143913210b39898b391b321b0b21091b8b39898b361b3b451b031) = box27970_10_gram102_run96 :=
  run_from_eq row27970Orientation.signs 32 69 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210a8b9b39871b498b391b38193ba53b45343b1b7812180b39898b382b391b380b38193b45343b143913210b39898b391b321b0b21091b8b39898b361b3b451b031 box27970_10_gram102_run0_eq (run_from_eq row27970Orientation.signs 32 37 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210 box27970_10_gram102_run32_eq (run_from_eq row27970Orientation.signs 32 5 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b7818271 box27970_10_gram102_run64_eq (box27970_10_gram102_run96_eq)))

private def box27970_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram102_run96 0 0 1 11 (46685152228993) false).map Grid.toRows)
private def box27970_10_gram102_left : Option (Grid 12) := box27970_10_gram102_leftRows.map Grid.ofRows
private theorem box27970_10_gram102_left_eq : splitChild? row27970Orientation.signs box27970_10_gram102_run96 0 0 1 11 (46685152228993) false = box27970_10_gram102_left := by decide +kernel

private def box27970_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram102_run96 0 0 1 11 (46685152228993) true).map Grid.toRows)
private def box27970_10_gram102_right : Option (Grid 12) := box27970_10_gram102_rightRows.map Grid.ofRows
private theorem box27970_10_gram102_right_eq : splitChild? row27970Orientation.signs box27970_10_gram102_run96 0 0 1 11 (46685152228993) true = box27970_10_gram102_right := by decide +kernel

private def box27970_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram102_left.bind (run row27970Orientation.signs 18 0x321032b621b6b2a6a283ba43637276b173b143b182b132b1b781b261b23161b021803210))).map Grid.toRows)
private def box27970_10_gram103_run0 : Option (Grid 12) := box27970_10_gram103_run0Rows.map Grid.ofRows
private theorem box27970_10_gram103_run0_eq : (box27970_10_gram102_left.bind (run row27970Orientation.signs 18 0x321032b621b6b2a6a283ba43637276b173b143b182b132b1b781b261b23161b021803210)) = box27970_10_gram103_run0 := by decide +kernel

private theorem box27970_10_gram103_run : box27970_10_gram102_left.bind (run row27970Orientation.signs 18 0x321032b621b6b2a6a283ba43637276b173b143b182b132b1b781b261b23161b021803210) = box27970_10_gram103_run0 :=
  box27970_10_gram103_run0_eq

def box27970_10_gram103 : Tree 12 := .close 18 0x321032b621b6b2a6a283ba43637276b173b143b182b132b1b781b261b23161b021803210
private theorem box27970_10_gram103_checked : box27970_10_gram103.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram102_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram103_run (by decide +kernel)

private def box27970_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram102_right.bind (run row27970Orientation.signs 32 0xba93a3b2ba62ba3232b1a2818271b261826161b02180b2103210a8b9a2b6a39571b4a19495b394b391b381b361b380b3ba4353b143b1b7818271b451b231b03121803210))).map Grid.toRows)
private def box27970_10_gram104_run0 : Option (Grid 12) := box27970_10_gram104_run0Rows.map Grid.ofRows
private theorem box27970_10_gram104_run0_eq : (box27970_10_gram102_right.bind (run row27970Orientation.signs 32 0xba93a3b2ba62ba3232b1a2818271b261826161b02180b2103210a8b9a2b6a39571b4a19495b394b391b381b361b380b3ba4353b143b1b7818271b451b231b03121803210)) = box27970_10_gram104_run0 := by decide +kernel

private def box27970_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram104_run0.bind (run row27970Orientation.signs 2 0xba93a3b2))).map Grid.toRows)
private def box27970_10_gram104_run32 : Option (Grid 12) := box27970_10_gram104_run32Rows.map Grid.ofRows
private theorem box27970_10_gram104_run32_eq : (box27970_10_gram104_run0.bind (run row27970Orientation.signs 2 0xba93a3b2)) = box27970_10_gram104_run32 := by decide +kernel

private theorem box27970_10_gram104_run : box27970_10_gram102_right.bind (run row27970Orientation.signs 34 0xba93a3b2ba62ba3232b1a2818271b261826161b02180b2103210a8b9a2b6a39571b4a19495b394b391b381b361b380b3ba4353b143b1b7818271b451b231b03121803210) = box27970_10_gram104_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0xba93a3b2ba62ba3232b1a2818271b261826161b02180b2103210a8b9a2b6a39571b4a19495b394b391b381b361b380b3ba4353b143b1b7818271b451b231b03121803210 box27970_10_gram104_run0_eq (box27970_10_gram104_run32_eq)

def box27970_10_gram104 : Tree 12 := .close 34 0xba93a3b2ba62ba3232b1a2818271b261826161b02180b2103210a8b9a2b6a39571b4a19495b394b391b381b361b380b3ba4353b143b1b7818271b451b231b03121803210
private theorem box27970_10_gram104_checked : box27970_10_gram104.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram102_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram104_run (by decide +kernel)

def box27970_10_gram102 : Tree 12 := .split 101 0xa395a19571b495b391b380b3819332b1b781b281827121808271218061a8b3988271218071b498b391b380b38193b78182712180b39871b498b391b380b38193b453b04343b1b78182712180b39871b498b391b380b38193b45343b1b78182712180b39871b498b391b380b38193b78182712180b39871b498b382b391b380b38193b45343b1b7813210a8b9b39871b498b391b38193ba53b45343b1b7812180b39898b382b391b380b38193b45343b143913210b39898b391b321b0b21091b8b39898b361b3b451b031 1 11 (46685152228993) box27970_10_gram103 box27970_10_gram104
private theorem box27970_10_gram102_checked : box27970_10_gram102.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram102_run box27970_10_gram102_left_eq box27970_10_gram102_right_eq box27970_10_gram103_checked box27970_10_gram104_checked

private def box27970_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram101_right.bind (run row27970Orientation.signs 13 0x91b8b398a39598b395b3b39898b381b361b3b39898b3b39898b3))).map Grid.toRows)
private def box27970_10_gram105_run0 : Option (Grid 12) := box27970_10_gram105_run0Rows.map Grid.ofRows
private theorem box27970_10_gram105_run0_eq : (box27970_10_gram101_right.bind (run row27970Orientation.signs 13 0x91b8b398a39598b395b3b39898b381b361b3b39898b3b39898b3)) = box27970_10_gram105_run0 := by decide +kernel

private theorem box27970_10_gram105_run : box27970_10_gram101_right.bind (run row27970Orientation.signs 13 0x91b8b398a39598b395b3b39898b381b361b3b39898b3b39898b3) = box27970_10_gram105_run0 :=
  box27970_10_gram105_run0_eq

private def box27970_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram105_run0 0 0 1 11 (91244018958479) false).map Grid.toRows)
private def box27970_10_gram105_left : Option (Grid 12) := box27970_10_gram105_leftRows.map Grid.ofRows
private theorem box27970_10_gram105_left_eq : splitChild? row27970Orientation.signs box27970_10_gram105_run0 0 0 1 11 (91244018958479) false = box27970_10_gram105_left := by decide +kernel

private def box27970_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram105_run0 0 0 1 11 (91244018958479) true).map Grid.toRows)
private def box27970_10_gram105_right : Option (Grid 12) := box27970_10_gram105_rightRows.map Grid.ofRows
private theorem box27970_10_gram105_right_eq : splitChild? row27970Orientation.signs box27970_10_gram105_run0 0 0 1 11 (91244018958479) true = box27970_10_gram105_right := by decide +kernel

private def box27970_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram105_left.bind (run row27970Orientation.signs 32 0x42a942b74287a2b692b6b2a682a6ba4342b1b7819681a28192818271b26161b021b0b210a8b9a39592b4a194b27494b384b391b381b3ba5353b143b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram106_run0 : Option (Grid 12) := box27970_10_gram106_run0Rows.map Grid.ofRows
private theorem box27970_10_gram106_run0_eq : (box27970_10_gram105_left.bind (run row27970Orientation.signs 32 0x42a942b74287a2b692b6b2a682a6ba4342b1b7819681a28192818271b26161b021b0b210a8b9a39592b4a194b27494b384b391b381b3ba5353b143b1b781b451b031)) = box27970_10_gram106_run0 := by decide +kernel

private def box27970_10_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram106_run0.bind (run row27970Orientation.signs 1 0x42a9))).map Grid.toRows)
private def box27970_10_gram106_run32 : Option (Grid 12) := box27970_10_gram106_run32Rows.map Grid.ofRows
private theorem box27970_10_gram106_run32_eq : (box27970_10_gram106_run0.bind (run row27970Orientation.signs 1 0x42a9)) = box27970_10_gram106_run32 := by decide +kernel

private theorem box27970_10_gram106_run : box27970_10_gram105_left.bind (run row27970Orientation.signs 33 0x42a942b74287a2b692b6b2a682a6ba4342b1b7819681a28192818271b26161b021b0b210a8b9a39592b4a194b27494b384b391b381b3ba5353b143b1b781b451b031) = box27970_10_gram106_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x42a942b74287a2b692b6b2a682a6ba4342b1b7819681a28192818271b26161b021b0b210a8b9a39592b4a194b27494b384b391b381b3ba5353b143b1b781b451b031 box27970_10_gram106_run0_eq (box27970_10_gram106_run32_eq)

def box27970_10_gram106 : Tree 12 := .close 33 0x42a942b74287a2b692b6b2a682a6ba4342b1b7819681a28192818271b26161b021b0b210a8b9a39592b4a194b27494b384b391b381b3ba5353b143b1b781b451b031
private theorem box27970_10_gram106_checked : box27970_10_gram106.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram106_run (by decide +kernel)

private def box27970_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram105_right.bind (run row27970Orientation.signs 32 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b38193ba5353b1a8919681a2818271b4517541b03161b021b0a8b9ba95a395a19575b471b4a194b274b15495b385b394b391b381b3ba5353b143b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram107_run0 : Option (Grid 12) := box27970_10_gram107_run0Rows.map Grid.ofRows
private theorem box27970_10_gram107_run0_eq : (box27970_10_gram105_right.bind (run row27970Orientation.signs 32 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b38193ba5353b1a8919681a2818271b4517541b03161b021b0a8b9ba95a395a19575b471b4a194b274b15495b385b394b391b381b3ba5353b143b1b781b451b031)) = box27970_10_gram107_run0 := by decide +kernel

private def box27970_10_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram107_run0.bind (run row27970Orientation.signs 32 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b3))).map Grid.toRows)
private def box27970_10_gram107_run32 : Option (Grid 12) := box27970_10_gram107_run32Rows.map Grid.ofRows
private theorem box27970_10_gram107_run32_eq : (box27970_10_gram107_run0.bind (run row27970Orientation.signs 32 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b3)) = box27970_10_gram107_run32 := by decide +kernel

private def box27970_10_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram107_run32.bind (run row27970Orientation.signs 5 0xa2b6a286a891b2818271))).map Grid.toRows)
private def box27970_10_gram107_run64 : Option (Grid 12) := box27970_10_gram107_run64Rows.map Grid.ofRows
private theorem box27970_10_gram107_run64_eq : (box27970_10_gram107_run32.bind (run row27970Orientation.signs 5 0xa2b6a286a891b2818271)) = box27970_10_gram107_run64 := by decide +kernel

private theorem box27970_10_gram107_run : box27970_10_gram105_right.bind (run row27970Orientation.signs 69 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b38193ba5353b1a8919681a2818271b4517541b03161b021b0a8b9ba95a395a19575b471b4a194b274b15495b385b394b391b381b3ba5353b143b1b781b451b031) = box27970_10_gram107_run64 :=
  run_from_eq row27970Orientation.signs 32 37 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b38193ba5353b1a8919681a2818271b4517541b03161b021b0a8b9ba95a395a19575b471b4a194b274b15495b385b394b391b381b3ba5353b143b1b781b451b031 box27970_10_gram107_run0_eq (run_from_eq row27970Orientation.signs 32 5 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b3 box27970_10_gram107_run32_eq (box27970_10_gram107_run64_eq))

def box27970_10_gram107 : Tree 12 := .close 69 0xa2b6a286a891b2818271a1902190ba4082a692a5a195a095b15495b391b38193a06253b152b160b140b15091a28192818271b451b031903121b0a8b961a85287b2a692a682a6b15491b38193ba5353b1a8919681a2818271b4517541b03161b021b0a8b9ba95a395a19575b471b4a194b274b15495b385b394b391b381b3ba5353b143b1b781b451b031
private theorem box27970_10_gram107_checked : box27970_10_gram107.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram107_run (by decide +kernel)

def box27970_10_gram105 : Tree 12 := .split 13 0x91b8b398a39598b395b3b39898b381b361b3b39898b3b39898b3 1 11 (91244018958479) box27970_10_gram106 box27970_10_gram107
private theorem box27970_10_gram105_checked : box27970_10_gram105.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram101_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram105_run box27970_10_gram105_left_eq box27970_10_gram105_right_eq box27970_10_gram106_checked box27970_10_gram107_checked

def box27970_10_gram101 : Tree 12 := .split 15 0xb39898b3b39898b3b39898b3b39898b38593b093b39898b363b8b39898b3 1 11 (68964585593736) box27970_10_gram102 box27970_10_gram105
theorem box27970_10_gram101_checked : box27970_10_gram101.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram101_run box27970_10_gram101_left_eq box27970_10_gram101_right_eq box27970_10_gram102_checked box27970_10_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
