module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram30_right.bind (run row27702Orientation.signs 9 0xa9b8a1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_15_gram112_run0 : Option (Grid 12) := box27702_15_gram112_run0Rows.map Grid.ofRows
private theorem box27702_15_gram112_run0_eq : (box27702_15_gram30_right.bind (run row27702Orientation.signs 9 0xa9b8a1b5b184849398b184b143b1ba81b041)) = box27702_15_gram112_run0 := by decide +kernel

private theorem box27702_15_gram112_run : box27702_15_gram30_right.bind (run row27702Orientation.signs 9 0xa9b8a1b5b184849398b184b143b1ba81b041) = box27702_15_gram112_run0 :=
  box27702_15_gram112_run0_eq

private def box27702_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram112_run0 0 0 3 11 (-91553004433140) false).map Grid.toRows)
private def box27702_15_gram112_left : Option (Grid 12) := box27702_15_gram112_leftRows.map Grid.ofRows
private theorem box27702_15_gram112_left_eq : splitChild? row27702Orientation.signs box27702_15_gram112_run0 0 0 3 11 (-91553004433140) false = box27702_15_gram112_left := by decide +kernel

private def box27702_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram112_run0 0 0 3 11 (-91553004433140) true).map Grid.toRows)
private def box27702_15_gram112_right : Option (Grid 12) := box27702_15_gram112_rightRows.map Grid.ofRows
private theorem box27702_15_gram112_right_eq : splitChild? row27702Orientation.signs box27702_15_gram112_run0 0 0 3 11 (-91553004433140) true = box27702_15_gram112_right := by decide +kernel

private def box27702_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram112_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_15_gram113_run0 : Option (Grid 12) := box27702_15_gram113_run0Rows.map Grid.ofRows
private theorem box27702_15_gram113_run0_eq : (box27702_15_gram112_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_15_gram113_run0 := by decide +kernel

private theorem box27702_15_gram113_run : box27702_15_gram112_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_15_gram113_run0 :=
  box27702_15_gram113_run0_eq

def box27702_15_gram113 : Tree 12 := .close 1 0x43b1
private theorem box27702_15_gram113_checked : box27702_15_gram113.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram113_run (by decide +kernel)

private def box27702_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram112_right.bind (run row27702Orientation.signs 4 0x63b8a698b38698b3))).map Grid.toRows)
private def box27702_15_gram114_run0 : Option (Grid 12) := box27702_15_gram114_run0Rows.map Grid.ofRows
private theorem box27702_15_gram114_run0_eq : (box27702_15_gram112_right.bind (run row27702Orientation.signs 4 0x63b8a698b38698b3)) = box27702_15_gram114_run0 := by decide +kernel

private theorem box27702_15_gram114_run : box27702_15_gram112_right.bind (run row27702Orientation.signs 4 0x63b8a698b38698b3) = box27702_15_gram114_run0 :=
  box27702_15_gram114_run0_eq

private def box27702_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram114_run0 0 0 1 11 (128141786330511) false).map Grid.toRows)
private def box27702_15_gram114_left : Option (Grid 12) := box27702_15_gram114_leftRows.map Grid.ofRows
private theorem box27702_15_gram114_left_eq : splitChild? row27702Orientation.signs box27702_15_gram114_run0 0 0 1 11 (128141786330511) false = box27702_15_gram114_left := by decide +kernel

private def box27702_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram114_run0 0 0 1 11 (128141786330511) true).map Grid.toRows)
private def box27702_15_gram114_right : Option (Grid 12) := box27702_15_gram114_rightRows.map Grid.ofRows
private theorem box27702_15_gram114_right_eq : splitChild? row27702Orientation.signs box27702_15_gram114_run0 0 0 1 11 (128141786330511) true = box27702_15_gram114_right := by decide +kernel

private def box27702_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram114_left.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_15_gram115_run0 : Option (Grid 12) := box27702_15_gram115_run0Rows.map Grid.ofRows
private theorem box27702_15_gram115_run0_eq : (box27702_15_gram114_left.bind (run row27702Orientation.signs 1 0xb386)) = box27702_15_gram115_run0 := by decide +kernel

private theorem box27702_15_gram115_run : box27702_15_gram114_left.bind (run row27702Orientation.signs 1 0xb386) = box27702_15_gram115_run0 :=
  box27702_15_gram115_run0_eq

private def box27702_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram115_run0 0 0 3 11 (-73949667240830) false).map Grid.toRows)
private def box27702_15_gram115_left : Option (Grid 12) := box27702_15_gram115_leftRows.map Grid.ofRows
private theorem box27702_15_gram115_left_eq : splitChild? row27702Orientation.signs box27702_15_gram115_run0 0 0 3 11 (-73949667240830) false = box27702_15_gram115_left := by decide +kernel

private def box27702_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram115_run0 0 0 3 11 (-73949667240830) true).map Grid.toRows)
private def box27702_15_gram115_right : Option (Grid 12) := box27702_15_gram115_rightRows.map Grid.ofRows
private theorem box27702_15_gram115_right_eq : splitChild? row27702Orientation.signs box27702_15_gram115_run0 0 0 3 11 (-73949667240830) true = box27702_15_gram115_right := by decide +kernel

private def box27702_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram115_left.bind (run row27702Orientation.signs 11 0x82308091403163b9a9b8618498b364b391b3849343b1))).map Grid.toRows)
private def box27702_15_gram116_run0 : Option (Grid 12) := box27702_15_gram116_run0Rows.map Grid.ofRows
private theorem box27702_15_gram116_run0_eq : (box27702_15_gram115_left.bind (run row27702Orientation.signs 11 0x82308091403163b9a9b8618498b364b391b3849343b1)) = box27702_15_gram116_run0 := by decide +kernel

private theorem box27702_15_gram116_run : box27702_15_gram115_left.bind (run row27702Orientation.signs 11 0x82308091403163b9a9b8618498b364b391b3849343b1) = box27702_15_gram116_run0 :=
  box27702_15_gram116_run0_eq

private def box27702_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram116_run0 0 0 1 11 (117649628383368) false).map Grid.toRows)
private def box27702_15_gram116_left : Option (Grid 12) := box27702_15_gram116_leftRows.map Grid.ofRows
private theorem box27702_15_gram116_left_eq : splitChild? row27702Orientation.signs box27702_15_gram116_run0 0 0 1 11 (117649628383368) false = box27702_15_gram116_left := by decide +kernel

private def box27702_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram116_run0 0 0 1 11 (117649628383368) true).map Grid.toRows)
private def box27702_15_gram116_right : Option (Grid 12) := box27702_15_gram116_rightRows.map Grid.ofRows
private theorem box27702_15_gram116_right_eq : splitChild? row27702Orientation.signs box27702_15_gram116_run0 0 0 1 11 (117649628383368) true = box27702_15_gram116_right := by decide +kernel

private def box27702_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram116_left.bind (run row27702Orientation.signs 18 0x21b092b6b263321021b0b263321021b0b261534152b021b0541061b881b454b150b1b031))).map Grid.toRows)
private def box27702_15_gram117_run0 : Option (Grid 12) := box27702_15_gram117_run0Rows.map Grid.ofRows
private theorem box27702_15_gram117_run0_eq : (box27702_15_gram116_left.bind (run row27702Orientation.signs 18 0x21b092b6b263321021b0b263321021b0b261534152b021b0541061b881b454b150b1b031)) = box27702_15_gram117_run0 := by decide +kernel

private theorem box27702_15_gram117_run : box27702_15_gram116_left.bind (run row27702Orientation.signs 18 0x21b092b6b263321021b0b263321021b0b261534152b021b0541061b881b454b150b1b031) = box27702_15_gram117_run0 :=
  box27702_15_gram117_run0_eq

private def box27702_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram117_run0 0 0 3 11 (-82751335836985) false).map Grid.toRows)
private def box27702_15_gram117_left : Option (Grid 12) := box27702_15_gram117_leftRows.map Grid.ofRows
private theorem box27702_15_gram117_left_eq : splitChild? row27702Orientation.signs box27702_15_gram117_run0 0 0 3 11 (-82751335836985) false = box27702_15_gram117_left := by decide +kernel

private def box27702_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram117_run0 0 0 3 11 (-82751335836985) true).map Grid.toRows)
private def box27702_15_gram117_right : Option (Grid 12) := box27702_15_gram117_rightRows.map Grid.ofRows
private theorem box27702_15_gram117_right_eq : splitChild? row27702Orientation.signs box27702_15_gram117_run0 0 0 3 11 (-82751335836985) true = box27702_15_gram117_right := by decide +kernel

private def box27702_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram117_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a281826132b021b0a4b8a29581b4618495b364b361b3b4938493b26343b182b152b1b0313210))).map Grid.toRows)
private def box27702_15_gram118_run0 : Option (Grid 12) := box27702_15_gram118_run0Rows.map Grid.ofRows
private theorem box27702_15_gram118_run0_eq : (box27702_15_gram117_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a281826132b021b0a4b8a29581b4618495b364b361b3b4938493b26343b182b152b1b0313210)) = box27702_15_gram118_run0 := by decide +kernel

private theorem box27702_15_gram118_run : box27702_15_gram117_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a281826132b021b0a4b8a29581b4618495b364b361b3b4938493b26343b182b152b1b0313210) = box27702_15_gram118_run0 :=
  box27702_15_gram118_run0_eq

def box27702_15_gram118 : Tree 12 := .close 22 0xb42042a7b263a281826132b021b0a4b8a29581b4618495b364b361b3b4938493b26343b182b152b1b0313210
private theorem box27702_15_gram118_checked : box27702_15_gram118.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram118_run (by decide +kernel)

private def box27702_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram117_right.bind (run row27702Orientation.signs 32 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b03210819390836083b26382b1809121b09140321081939083b263809121b09140321061b39083b26321b086b963b9a4b8a295618498b395b364b391b380b3b493b26352b13210))).map Grid.toRows)
private def box27702_15_gram119_run0 : Option (Grid 12) := box27702_15_gram119_run0Rows.map Grid.ofRows
private theorem box27702_15_gram119_run0_eq : (box27702_15_gram117_right.bind (run row27702Orientation.signs 32 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b03210819390836083b26382b1809121b09140321081939083b263809121b09140321061b39083b26321b086b963b9a4b8a295618498b395b364b391b380b3b493b26352b13210)) = box27702_15_gram119_run0 := by decide +kernel

private def box27702_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram119_run0.bind (run row27702Orientation.signs 32 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b0321081939083))).map Grid.toRows)
private def box27702_15_gram119_run32 : Option (Grid 12) := box27702_15_gram119_run32Rows.map Grid.ofRows
private theorem box27702_15_gram119_run32_eq : (box27702_15_gram119_run0.bind (run row27702Orientation.signs 32 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b0321081939083)) = box27702_15_gram119_run32 := by decide +kernel

private def box27702_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram119_run32.bind (run row27702Orientation.signs 16 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0))).map Grid.toRows)
private def box27702_15_gram119_run64 : Option (Grid 12) := box27702_15_gram119_run64Rows.map Grid.ofRows
private theorem box27702_15_gram119_run64_eq : (box27702_15_gram119_run32.bind (run row27702Orientation.signs 16 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0)) = box27702_15_gram119_run64 := by decide +kernel

private theorem box27702_15_gram119_run : box27702_15_gram117_right.bind (run row27702Orientation.signs 80 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b03210819390836083b26382b1809121b09140321081939083b263809121b09140321061b39083b26321b086b963b9a4b8a295618498b395b364b391b380b3b493b26352b13210) = box27702_15_gram119_run64 :=
  run_from_eq row27702Orientation.signs 32 48 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b03210819390836083b26382b1809121b09140321081939083b263809121b09140321061b39083b26321b086b963b9a4b8a295618498b395b364b391b380b3b493b26352b13210 box27702_15_gram119_run0_eq (run_from_eq row27702Orientation.signs 32 16 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b0321081939083 box27702_15_gram119_run32_eq (box27702_15_gram119_run64_eq))

private def box27702_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram119_run64 0 0 1 11 (112403549409796) false).map Grid.toRows)
private def box27702_15_gram119_left : Option (Grid 12) := box27702_15_gram119_leftRows.map Grid.ofRows
private theorem box27702_15_gram119_left_eq : splitChild? row27702Orientation.signs box27702_15_gram119_run64 0 0 1 11 (112403549409796) false = box27702_15_gram119_left := by decide +kernel

private def box27702_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram119_run64 0 0 1 11 (112403549409796) true).map Grid.toRows)
private def box27702_15_gram119_right : Option (Grid 12) := box27702_15_gram119_rightRows.map Grid.ofRows
private theorem box27702_15_gram119_right_eq : splitChild? row27702Orientation.signs box27702_15_gram119_run64 0 0 1 11 (112403549409796) true = box27702_15_gram119_right := by decide +kernel

private def box27702_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram119_left.bind (run row27702Orientation.signs 25 0x5240542052a742a7a274a47252b1a281b261826142b021b075909740b24042a761b37062764250b1a2818261b03142b021b0))).map Grid.toRows)
private def box27702_15_gram120_run0 : Option (Grid 12) := box27702_15_gram120_run0Rows.map Grid.ofRows
private theorem box27702_15_gram120_run0_eq : (box27702_15_gram119_left.bind (run row27702Orientation.signs 25 0x5240542052a742a7a274a47252b1a281b261826142b021b075909740b24042a761b37062764250b1a2818261b03142b021b0)) = box27702_15_gram120_run0 := by decide +kernel

private theorem box27702_15_gram120_run : box27702_15_gram119_left.bind (run row27702Orientation.signs 25 0x5240542052a742a7a274a47252b1a281b261826142b021b075909740b24042a761b37062764250b1a2818261b03142b021b0) = box27702_15_gram120_run0 :=
  box27702_15_gram120_run0_eq

def box27702_15_gram120 : Tree 12 := .close 25 0x5240542052a742a7a274a47252b1a281b261826142b021b075909740b24042a761b37062764250b1a2818261b03142b021b0
private theorem box27702_15_gram120_checked : box27702_15_gram120.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram120_run (by decide +kernel)

private def box27702_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram119_right.bind (run row27702Orientation.signs 17 0xa274a472a281826142b021b0b240a4b8a1b581b4b493849343b182b1ba81b041b031))).map Grid.toRows)
private def box27702_15_gram121_run0 : Option (Grid 12) := box27702_15_gram121_run0Rows.map Grid.ofRows
private theorem box27702_15_gram121_run0_eq : (box27702_15_gram119_right.bind (run row27702Orientation.signs 17 0xa274a472a281826142b021b0b240a4b8a1b581b4b493849343b182b1ba81b041b031)) = box27702_15_gram121_run0 := by decide +kernel

private theorem box27702_15_gram121_run : box27702_15_gram119_right.bind (run row27702Orientation.signs 17 0xa274a472a281826142b021b0b240a4b8a1b581b4b493849343b182b1ba81b041b031) = box27702_15_gram121_run0 :=
  box27702_15_gram121_run0_eq

def box27702_15_gram121 : Tree 12 := .close 17 0xa274a472a281826142b021b0b240a4b8a1b581b4b493849343b182b1ba81b041b031
private theorem box27702_15_gram121_checked : box27702_15_gram121.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram121_run (by decide +kernel)

def box27702_15_gram119 : Tree 12 := .split 80 0x42a7b263a281826121b0321032b4b26382b121b0321032b4b263974242b021b0321042a792b632b4b263a281826121b0321032b4b26342b021b0321042a732b4b26382b1a281826121b0321042a7b26382b1a281826142b021b03210819390836083b26382b1809121b09140321081939083b263809121b09140321061b39083b26321b086b963b9a4b8a295618498b395b364b391b380b3b493b26352b13210 1 11 (112403549409796) box27702_15_gram120 box27702_15_gram121
private theorem box27702_15_gram119_checked : box27702_15_gram119.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram119_run box27702_15_gram119_left_eq box27702_15_gram119_right_eq box27702_15_gram120_checked box27702_15_gram121_checked

def box27702_15_gram117 : Tree 12 := .split 18 0x21b092b6b263321021b0b263321021b0b261534152b021b0541061b881b454b150b1b031 3 11 (-82751335836985) box27702_15_gram118 box27702_15_gram119
private theorem box27702_15_gram117_checked : box27702_15_gram117.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram117_run box27702_15_gram117_left_eq box27702_15_gram117_right_eq box27702_15_gram118_checked box27702_15_gram119_checked

private def box27702_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram116_right.bind (run row27702Orientation.signs 27 0xa06260b1a091a981a681a281826121b0b26086b961b960b961b8a1b5a0b581b4849398439143904384b143b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_15_gram122_run0 : Option (Grid 12) := box27702_15_gram122_run0Rows.map Grid.ofRows
private theorem box27702_15_gram122_run0_eq : (box27702_15_gram116_right.bind (run row27702Orientation.signs 27 0xa06260b1a091a981a681a281826121b0b26086b961b960b961b8a1b5a0b581b4849398439143904384b143b140b1ba81b041b431b031)) = box27702_15_gram122_run0 := by decide +kernel

private theorem box27702_15_gram122_run : box27702_15_gram116_right.bind (run row27702Orientation.signs 27 0xa06260b1a091a981a681a281826121b0b26086b961b960b961b8a1b5a0b581b4849398439143904384b143b140b1ba81b041b431b031) = box27702_15_gram122_run0 :=
  box27702_15_gram122_run0_eq

def box27702_15_gram122 : Tree 12 := .close 27 0xa06260b1a091a981a681a281826121b0b26086b961b960b961b8a1b5a0b581b4849398439143904384b143b140b1ba81b041b431b031
private theorem box27702_15_gram122_checked : box27702_15_gram122.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram122_run (by decide +kernel)

def box27702_15_gram116 : Tree 12 := .split 11 0x82308091403163b9a9b8618498b364b391b3849343b1 1 11 (117649628383368) box27702_15_gram117 box27702_15_gram122
private theorem box27702_15_gram116_checked : box27702_15_gram116.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram116_run box27702_15_gram116_left_eq box27702_15_gram116_right_eq box27702_15_gram117_checked box27702_15_gram122_checked

private def box27702_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram115_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3))).map Grid.toRows)
private def box27702_15_gram123_run0 : Option (Grid 12) := box27702_15_gram123_run0Rows.map Grid.ofRows
private theorem box27702_15_gram123_run0_eq : (box27702_15_gram115_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3)) = box27702_15_gram123_run0 := by decide +kernel

private theorem box27702_15_gram123_run : box27702_15_gram115_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3) = box27702_15_gram123_run0 :=
  box27702_15_gram123_run0_eq

def box27702_15_gram123 : Tree 12 := .close 5 0xb96363b963b8b39898b3
private theorem box27702_15_gram123_checked : box27702_15_gram123.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram123_run (by decide +kernel)

def box27702_15_gram115 : Tree 12 := .split 1 0xb386 3 11 (-73949667240830) box27702_15_gram116 box27702_15_gram123
private theorem box27702_15_gram115_checked : box27702_15_gram115.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram115_run box27702_15_gram115_left_eq box27702_15_gram115_right_eq box27702_15_gram116_checked box27702_15_gram123_checked

private def box27702_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram114_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_15_gram124_run0 : Option (Grid 12) := box27702_15_gram124_run0Rows.map Grid.ofRows
private theorem box27702_15_gram124_run0_eq : (box27702_15_gram114_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_15_gram124_run0 := by decide +kernel

private theorem box27702_15_gram124_run : box27702_15_gram114_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_15_gram124_run0 :=
  box27702_15_gram124_run0_eq

def box27702_15_gram124 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_15_gram124_checked : box27702_15_gram124.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram124_run (by decide +kernel)

def box27702_15_gram114 : Tree 12 := .split 4 0x63b8a698b38698b3 1 11 (128141786330511) box27702_15_gram115 box27702_15_gram124
private theorem box27702_15_gram114_checked : box27702_15_gram114.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram114_run box27702_15_gram114_left_eq box27702_15_gram114_right_eq box27702_15_gram115_checked box27702_15_gram124_checked

def box27702_15_gram112 : Tree 12 := .split 9 0xa9b8a1b5b184849398b184b143b1ba81b041 3 11 (-91553004433140) box27702_15_gram113 box27702_15_gram114
theorem box27702_15_gram112_checked : box27702_15_gram112.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram112_run box27702_15_gram112_left_eq box27702_15_gram112_right_eq box27702_15_gram113_checked box27702_15_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
