module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram32_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_14_gram110_run0 : Option (Grid 12) := box27702_14_gram110_run0Rows.map Grid.ofRows
private theorem box27702_14_gram110_run0_eq : (box27702_14_gram32_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_14_gram110_run0 := by decide +kernel

private theorem box27702_14_gram110_run : box27702_14_gram32_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_14_gram110_run0 :=
  box27702_14_gram110_run0_eq

private def box27702_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram110_run0 0 0 3 11 (-90876376436063) false).map Grid.toRows)
private def box27702_14_gram110_left : Option (Grid 12) := box27702_14_gram110_leftRows.map Grid.ofRows
private theorem box27702_14_gram110_left_eq : splitChild? row27702Orientation.signs box27702_14_gram110_run0 0 0 3 11 (-90876376436063) false = box27702_14_gram110_left := by decide +kernel

private def box27702_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram110_run0 0 0 3 11 (-90876376436063) true).map Grid.toRows)
private def box27702_14_gram110_right : Option (Grid 12) := box27702_14_gram110_rightRows.map Grid.ofRows
private theorem box27702_14_gram110_right_eq : splitChild? row27702Orientation.signs box27702_14_gram110_run0 0 0 3 11 (-90876376436063) true = box27702_14_gram110_right := by decide +kernel

private def box27702_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram110_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_14_gram111_run0 : Option (Grid 12) := box27702_14_gram111_run0Rows.map Grid.ofRows
private theorem box27702_14_gram111_run0_eq : (box27702_14_gram110_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_14_gram111_run0 := by decide +kernel

private theorem box27702_14_gram111_run : box27702_14_gram110_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_14_gram111_run0 :=
  box27702_14_gram111_run0_eq

def box27702_14_gram111 : Tree 12 := .close 1 0x43b1
private theorem box27702_14_gram111_checked : box27702_14_gram111.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram111_run (by decide +kernel)

private def box27702_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram110_right.bind (run row27702Orientation.signs 4 0x86b963b998b3b386))).map Grid.toRows)
private def box27702_14_gram112_run0 : Option (Grid 12) := box27702_14_gram112_run0Rows.map Grid.ofRows
private theorem box27702_14_gram112_run0_eq : (box27702_14_gram110_right.bind (run row27702Orientation.signs 4 0x86b963b998b3b386)) = box27702_14_gram112_run0 := by decide +kernel

private theorem box27702_14_gram112_run : box27702_14_gram110_right.bind (run row27702Orientation.signs 4 0x86b963b998b3b386) = box27702_14_gram112_run0 :=
  box27702_14_gram112_run0_eq

private def box27702_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram112_run0 0 0 1 11 (129654691038923) false).map Grid.toRows)
private def box27702_14_gram112_left : Option (Grid 12) := box27702_14_gram112_leftRows.map Grid.ofRows
private theorem box27702_14_gram112_left_eq : splitChild? row27702Orientation.signs box27702_14_gram112_run0 0 0 1 11 (129654691038923) false = box27702_14_gram112_left := by decide +kernel

private def box27702_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram112_run0 0 0 1 11 (129654691038923) true).map Grid.toRows)
private def box27702_14_gram112_right : Option (Grid 12) := box27702_14_gram112_rightRows.map Grid.ofRows
private theorem box27702_14_gram112_right_eq : splitChild? row27702Orientation.signs box27702_14_gram112_run0 0 0 1 11 (129654691038923) true = box27702_14_gram112_right := by decide +kernel

private def box27702_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram112_left.bind (run row27702Orientation.signs 2 0x63b9b386))).map Grid.toRows)
private def box27702_14_gram113_run0 : Option (Grid 12) := box27702_14_gram113_run0Rows.map Grid.ofRows
private theorem box27702_14_gram113_run0_eq : (box27702_14_gram112_left.bind (run row27702Orientation.signs 2 0x63b9b386)) = box27702_14_gram113_run0 := by decide +kernel

private theorem box27702_14_gram113_run : box27702_14_gram112_left.bind (run row27702Orientation.signs 2 0x63b9b386) = box27702_14_gram113_run0 :=
  box27702_14_gram113_run0_eq

private def box27702_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram113_run0 0 0 3 11 (-73165358606687) false).map Grid.toRows)
private def box27702_14_gram113_left : Option (Grid 12) := box27702_14_gram113_leftRows.map Grid.ofRows
private theorem box27702_14_gram113_left_eq : splitChild? row27702Orientation.signs box27702_14_gram113_run0 0 0 3 11 (-73165358606687) false = box27702_14_gram113_left := by decide +kernel

private def box27702_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram113_run0 0 0 3 11 (-73165358606687) true).map Grid.toRows)
private def box27702_14_gram113_right : Option (Grid 12) := box27702_14_gram113_rightRows.map Grid.ofRows
private theorem box27702_14_gram113_right_eq : splitChild? row27702Orientation.signs box27702_14_gram113_run0 0 0 3 11 (-73165358606687) true = box27702_14_gram113_right := by decide +kernel

private def box27702_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram113_left.bind (run row27702Orientation.signs 17 0xa6818230a6b38041403163b9a9b8a3b861b8a6b581b4618498b365b364b3849343b1))).map Grid.toRows)
private def box27702_14_gram114_run0 : Option (Grid 12) := box27702_14_gram114_run0Rows.map Grid.ofRows
private theorem box27702_14_gram114_run0_eq : (box27702_14_gram113_left.bind (run row27702Orientation.signs 17 0xa6818230a6b38041403163b9a9b8a3b861b8a6b581b4618498b365b364b3849343b1)) = box27702_14_gram114_run0 := by decide +kernel

private theorem box27702_14_gram114_run : box27702_14_gram113_left.bind (run row27702Orientation.signs 17 0xa6818230a6b38041403163b9a9b8a3b861b8a6b581b4618498b365b364b3849343b1) = box27702_14_gram114_run0 :=
  box27702_14_gram114_run0_eq

private def box27702_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram114_run0 0 0 1 11 (118341937412156) false).map Grid.toRows)
private def box27702_14_gram114_left : Option (Grid 12) := box27702_14_gram114_leftRows.map Grid.ofRows
private theorem box27702_14_gram114_left_eq : splitChild? row27702Orientation.signs box27702_14_gram114_run0 0 0 1 11 (118341937412156) false = box27702_14_gram114_left := by decide +kernel

private def box27702_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram114_run0 0 0 1 11 (118341937412156) true).map Grid.toRows)
private def box27702_14_gram114_right : Option (Grid 12) := box27702_14_gram114_rightRows.map Grid.ofRows
private theorem box27702_14_gram114_right_eq : splitChild? row27702Orientation.signs box27702_14_gram114_run0 0 0 1 11 (118341937412156) true = box27702_14_gram114_right := by decide +kernel

private def box27702_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram114_left.bind (run row27702Orientation.signs 26 0x21b0b263321021b0b263321021b0b263321021b0b263b26121b03210b26121b0b261534121b05410b261504121b054b150b1b031))).map Grid.toRows)
private def box27702_14_gram115_run0 : Option (Grid 12) := box27702_14_gram115_run0Rows.map Grid.ofRows
private theorem box27702_14_gram115_run0_eq : (box27702_14_gram114_left.bind (run row27702Orientation.signs 26 0x21b0b263321021b0b263321021b0b263321021b0b263b26121b03210b26121b0b261534121b05410b261504121b054b150b1b031)) = box27702_14_gram115_run0 := by decide +kernel

private theorem box27702_14_gram115_run : box27702_14_gram114_left.bind (run row27702Orientation.signs 26 0x21b0b263321021b0b263321021b0b263321021b0b263b26121b03210b26121b0b261534121b05410b261504121b054b150b1b031) = box27702_14_gram115_run0 :=
  box27702_14_gram115_run0_eq

private def box27702_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram115_run0 0 0 3 11 (-82020867521375) false).map Grid.toRows)
private def box27702_14_gram115_left : Option (Grid 12) := box27702_14_gram115_leftRows.map Grid.ofRows
private theorem box27702_14_gram115_left_eq : splitChild? row27702Orientation.signs box27702_14_gram115_run0 0 0 3 11 (-82020867521375) false = box27702_14_gram115_left := by decide +kernel

private def box27702_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram115_run0 0 0 3 11 (-82020867521375) true).map Grid.toRows)
private def box27702_14_gram115_right : Option (Grid 12) := box27702_14_gram115_rightRows.map Grid.ofRows
private theorem box27702_14_gram115_right_eq : splitChild? row27702Orientation.signs box27702_14_gram115_run0 0 0 3 11 (-82020867521375) true = box27702_14_gram115_right := by decide +kernel

private def box27702_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram115_left.bind (run row27702Orientation.signs 32 0xa274a472a2b142b021b0b240a4b842a78493b263ba53a281a261826132b021b0a4b8a3b8a69581b4618498b3a6b395b365b364b361b3b4938493b26343b182b1b0313210))).map Grid.toRows)
private def box27702_14_gram116_run0 : Option (Grid 12) := box27702_14_gram116_run0Rows.map Grid.ofRows
private theorem box27702_14_gram116_run0_eq : (box27702_14_gram115_left.bind (run row27702Orientation.signs 32 0xa274a472a2b142b021b0b240a4b842a78493b263ba53a281a261826132b021b0a4b8a3b8a69581b4618498b3a6b395b365b364b361b3b4938493b26343b182b1b0313210)) = box27702_14_gram116_run0 := by decide +kernel

private def box27702_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram116_run0.bind (run row27702Orientation.signs 2 0xa274a472))).map Grid.toRows)
private def box27702_14_gram116_run32 : Option (Grid 12) := box27702_14_gram116_run32Rows.map Grid.ofRows
private theorem box27702_14_gram116_run32_eq : (box27702_14_gram116_run0.bind (run row27702Orientation.signs 2 0xa274a472)) = box27702_14_gram116_run32 := by decide +kernel

private theorem box27702_14_gram116_run : box27702_14_gram115_left.bind (run row27702Orientation.signs 34 0xa274a472a2b142b021b0b240a4b842a78493b263ba53a281a261826132b021b0a4b8a3b8a69581b4618498b3a6b395b365b364b361b3b4938493b26343b182b1b0313210) = box27702_14_gram116_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xa274a472a2b142b021b0b240a4b842a78493b263ba53a281a261826132b021b0a4b8a3b8a69581b4618498b3a6b395b365b364b361b3b4938493b26343b182b1b0313210 box27702_14_gram116_run0_eq (box27702_14_gram116_run32_eq)

def box27702_14_gram116 : Tree 12 := .close 34 0xa274a472a2b142b021b0b240a4b842a78493b263ba53a281a261826132b021b0a4b8a3b8a69581b4618498b3a6b395b365b364b361b3b4938493b26343b182b1b0313210
private theorem box27702_14_gram116_checked : box27702_14_gram116.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram116_run (by decide +kernel)

private def box27702_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram115_right.bind (run row27702Orientation.signs 27 0x8193b26382b19140321081939083809121b091409083b2638091a261321086b963b9a4b8a695618498b3a6b365b364b391b380b3b493))).map Grid.toRows)
private def box27702_14_gram117_run0 : Option (Grid 12) := box27702_14_gram117_run0Rows.map Grid.ofRows
private theorem box27702_14_gram117_run0_eq : (box27702_14_gram115_right.bind (run row27702Orientation.signs 27 0x8193b26382b19140321081939083809121b091409083b2638091a261321086b963b9a4b8a695618498b3a6b365b364b391b380b3b493)) = box27702_14_gram117_run0 := by decide +kernel

private theorem box27702_14_gram117_run : box27702_14_gram115_right.bind (run row27702Orientation.signs 27 0x8193b26382b19140321081939083809121b091409083b2638091a261321086b963b9a4b8a695618498b3a6b365b364b391b380b3b493) = box27702_14_gram117_run0 :=
  box27702_14_gram117_run0_eq

private def box27702_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram117_run0 0 0 1 11 (112685560598772) false).map Grid.toRows)
private def box27702_14_gram117_left : Option (Grid 12) := box27702_14_gram117_leftRows.map Grid.ofRows
private theorem box27702_14_gram117_left_eq : splitChild? row27702Orientation.signs box27702_14_gram117_run0 0 0 1 11 (112685560598772) false = box27702_14_gram117_left := by decide +kernel

private def box27702_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram117_run0 0 0 1 11 (112685560598772) true).map Grid.toRows)
private def box27702_14_gram117_right : Option (Grid 12) := box27702_14_gram117_rightRows.map Grid.ofRows
private theorem box27702_14_gram117_right_eq : splitChild? row27702Orientation.signs box27702_14_gram117_run0 0 0 1 11 (112685560598772) true = box27702_14_gram117_right := by decide +kernel

private def box27702_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram117_left.bind (run row27702Orientation.signs 27 0x542052a842a7a2748563a47285b154b152b182a1a281b2618261526142b021b061b842a765b381b361b353b150b1a2818261b03121b0))).map Grid.toRows)
private def box27702_14_gram118_run0 : Option (Grid 12) := box27702_14_gram118_run0Rows.map Grid.ofRows
private theorem box27702_14_gram118_run0_eq : (box27702_14_gram117_left.bind (run row27702Orientation.signs 27 0x542052a842a7a2748563a47285b154b152b182a1a281b2618261526142b021b061b842a765b381b361b353b150b1a2818261b03121b0)) = box27702_14_gram118_run0 := by decide +kernel

private theorem box27702_14_gram118_run : box27702_14_gram117_left.bind (run row27702Orientation.signs 27 0x542052a842a7a2748563a47285b154b152b182a1a281b2618261526142b021b061b842a765b381b361b353b150b1a2818261b03121b0) = box27702_14_gram118_run0 :=
  box27702_14_gram118_run0_eq

def box27702_14_gram118 : Tree 12 := .close 27 0x542052a842a7a2748563a47285b154b152b182a1a281b2618261526142b021b061b842a765b381b361b353b150b1a2818261b03121b0
private theorem box27702_14_gram118_checked : box27702_14_gram118.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram118_run (by decide +kernel)

private def box27702_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram117_right.bind (run row27702Orientation.signs 32 0x82a5a295926552a4a27495b385b365b38563a47285b154b152b1a981a281b2618261534152b042b021b0a9b8a4b842a7a1b581b4618464b391b361b3b493849354b143b182b1ba81a2818261b041b431b031))).map Grid.toRows)
private def box27702_14_gram119_run0 : Option (Grid 12) := box27702_14_gram119_run0Rows.map Grid.ofRows
private theorem box27702_14_gram119_run0_eq : (box27702_14_gram117_right.bind (run row27702Orientation.signs 32 0x82a5a295926552a4a27495b385b365b38563a47285b154b152b1a981a281b2618261534152b042b021b0a9b8a4b842a7a1b581b4618464b391b361b3b493849354b143b182b1ba81a2818261b041b431b031)) = box27702_14_gram119_run0 := by decide +kernel

private def box27702_14_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram119_run0.bind (run row27702Orientation.signs 9 0x82a5a295926552a4a27495b385b365b38563))).map Grid.toRows)
private def box27702_14_gram119_run32 : Option (Grid 12) := box27702_14_gram119_run32Rows.map Grid.ofRows
private theorem box27702_14_gram119_run32_eq : (box27702_14_gram119_run0.bind (run row27702Orientation.signs 9 0x82a5a295926552a4a27495b385b365b38563)) = box27702_14_gram119_run32 := by decide +kernel

private theorem box27702_14_gram119_run : box27702_14_gram117_right.bind (run row27702Orientation.signs 41 0x82a5a295926552a4a27495b385b365b38563a47285b154b152b1a981a281b2618261534152b042b021b0a9b8a4b842a7a1b581b4618464b391b361b3b493849354b143b182b1ba81a2818261b041b431b031) = box27702_14_gram119_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x82a5a295926552a4a27495b385b365b38563a47285b154b152b1a981a281b2618261534152b042b021b0a9b8a4b842a7a1b581b4618464b391b361b3b493849354b143b182b1ba81a2818261b041b431b031 box27702_14_gram119_run0_eq (box27702_14_gram119_run32_eq)

def box27702_14_gram119 : Tree 12 := .close 41 0x82a5a295926552a4a27495b385b365b38563a47285b154b152b1a981a281b2618261534152b042b021b0a9b8a4b842a7a1b581b4618464b391b361b3b493849354b143b182b1ba81a2818261b041b431b031
private theorem box27702_14_gram119_checked : box27702_14_gram119.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram119_run (by decide +kernel)

def box27702_14_gram117 : Tree 12 := .split 27 0x8193b26382b19140321081939083809121b091409083b2638091a261321086b963b9a4b8a695618498b3a6b365b364b391b380b3b493 1 11 (112685560598772) box27702_14_gram118 box27702_14_gram119
private theorem box27702_14_gram117_checked : box27702_14_gram117.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram115_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram117_run box27702_14_gram117_left_eq box27702_14_gram117_right_eq box27702_14_gram118_checked box27702_14_gram119_checked

def box27702_14_gram115 : Tree 12 := .split 26 0x21b0b263321021b0b263321021b0b263321021b0b263b26121b03210b26121b0b261534121b05410b261504121b054b150b1b031 3 11 (-82020867521375) box27702_14_gram116 box27702_14_gram117
private theorem box27702_14_gram115_checked : box27702_14_gram115.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram115_run box27702_14_gram115_left_eq box27702_14_gram115_right_eq box27702_14_gram116_checked box27702_14_gram117_checked

private def box27702_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram114_right.bind (run row27702Orientation.signs 26 0xa274a472a2814281826142b021b0b26086b961b960b9a4b861b8a1b581b4849398439143904384b143b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_14_gram120_run0 : Option (Grid 12) := box27702_14_gram120_run0Rows.map Grid.ofRows
private theorem box27702_14_gram120_run0_eq : (box27702_14_gram114_right.bind (run row27702Orientation.signs 26 0xa274a472a2814281826142b021b0b26086b961b960b9a4b861b8a1b581b4849398439143904384b143b140b1ba81b041b431b031)) = box27702_14_gram120_run0 := by decide +kernel

private theorem box27702_14_gram120_run : box27702_14_gram114_right.bind (run row27702Orientation.signs 26 0xa274a472a2814281826142b021b0b26086b961b960b9a4b861b8a1b581b4849398439143904384b143b140b1ba81b041b431b031) = box27702_14_gram120_run0 :=
  box27702_14_gram120_run0_eq

def box27702_14_gram120 : Tree 12 := .close 26 0xa274a472a2814281826142b021b0b26086b961b960b9a4b861b8a1b581b4849398439143904384b143b140b1ba81b041b431b031
private theorem box27702_14_gram120_checked : box27702_14_gram120.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram120_run (by decide +kernel)

def box27702_14_gram114 : Tree 12 := .split 17 0xa6818230a6b38041403163b9a9b8a3b861b8a6b581b4618498b365b364b3849343b1 1 11 (118341937412156) box27702_14_gram115 box27702_14_gram120
private theorem box27702_14_gram114_checked : box27702_14_gram114.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram114_run box27702_14_gram114_left_eq box27702_14_gram114_right_eq box27702_14_gram115_checked box27702_14_gram120_checked

private def box27702_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram113_right.bind (run row27702Orientation.signs 2 0xb69363b8))).map Grid.toRows)
private def box27702_14_gram121_run0 : Option (Grid 12) := box27702_14_gram121_run0Rows.map Grid.ofRows
private theorem box27702_14_gram121_run0_eq : (box27702_14_gram113_right.bind (run row27702Orientation.signs 2 0xb69363b8)) = box27702_14_gram121_run0 := by decide +kernel

private theorem box27702_14_gram121_run : box27702_14_gram113_right.bind (run row27702Orientation.signs 2 0xb69363b8) = box27702_14_gram121_run0 :=
  box27702_14_gram121_run0_eq

def box27702_14_gram121 : Tree 12 := .close 2 0xb69363b8
private theorem box27702_14_gram121_checked : box27702_14_gram121.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram121_run (by decide +kernel)

def box27702_14_gram113 : Tree 12 := .split 2 0x63b9b386 3 11 (-73165358606687) box27702_14_gram114 box27702_14_gram121
private theorem box27702_14_gram113_checked : box27702_14_gram113.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram113_run box27702_14_gram113_left_eq box27702_14_gram113_right_eq box27702_14_gram114_checked box27702_14_gram121_checked

private def box27702_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram112_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_14_gram122_run0 : Option (Grid 12) := box27702_14_gram122_run0Rows.map Grid.ofRows
private theorem box27702_14_gram122_run0_eq : (box27702_14_gram112_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_14_gram122_run0 := by decide +kernel

private theorem box27702_14_gram122_run : box27702_14_gram112_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_14_gram122_run0 :=
  box27702_14_gram122_run0_eq

def box27702_14_gram122 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_14_gram122_checked : box27702_14_gram122.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram112_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram122_run (by decide +kernel)

def box27702_14_gram112 : Tree 12 := .split 4 0x86b963b998b3b386 1 11 (129654691038923) box27702_14_gram113 box27702_14_gram122
private theorem box27702_14_gram112_checked : box27702_14_gram112.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram112_run box27702_14_gram112_left_eq box27702_14_gram112_right_eq box27702_14_gram113_checked box27702_14_gram122_checked

def box27702_14_gram110 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-90876376436063) box27702_14_gram111 box27702_14_gram112
theorem box27702_14_gram110_checked : box27702_14_gram110.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram110_run box27702_14_gram110_left_eq box27702_14_gram110_right_eq box27702_14_gram111_checked box27702_14_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
