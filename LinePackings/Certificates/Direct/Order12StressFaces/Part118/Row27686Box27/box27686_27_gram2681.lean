module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2680_left.bind (run row27686Orientation.signs 20 0x82736021502121303210703252a1a271213032102130321082302130a2739173a371327197318731))).map Grid.toRows)
private def box27686_27_gram2681_run0 : Option (Grid 12) := box27686_27_gram2681_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2681_run0_eq : (box27686_27_gram2680_left.bind (run row27686Orientation.signs 20 0x82736021502121303210703252a1a271213032102130321082302130a2739173a371327197318731)) = box27686_27_gram2681_run0 := by decide +kernel

private theorem box27686_27_gram2681_run : box27686_27_gram2680_left.bind (run row27686Orientation.signs 20 0x82736021502121303210703252a1a271213032102130321082302130a2739173a371327197318731) = box27686_27_gram2681_run0 :=
  box27686_27_gram2681_run0_eq

private def box27686_27_gram2681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2681_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram2681_left : Option (Grid 12) := box27686_27_gram2681_leftRows.map Grid.ofRows
private theorem box27686_27_gram2681_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2681_run0 0 0 1 10 (96003797649717) false = box27686_27_gram2681_left := by decide +kernel

private def box27686_27_gram2681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2681_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram2681_right : Option (Grid 12) := box27686_27_gram2681_rightRows.map Grid.ofRows
private theorem box27686_27_gram2681_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2681_run0 0 0 1 10 (96003797649717) true = box27686_27_gram2681_right := by decide +kernel

private def box27686_27_gram2682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2681_left.bind (run row27686Orientation.signs 31 0x409884a7a487807387a173814081a471873170318490984081a7a187718387a173814081847187319031803184a781a771838173807387a187a282a1a471))).map Grid.toRows)
private def box27686_27_gram2682_run0 : Option (Grid 12) := box27686_27_gram2682_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2682_run0_eq : (box27686_27_gram2681_left.bind (run row27686Orientation.signs 31 0x409884a7a487807387a173814081a471873170318490984081a7a187718387a173814081847187319031803184a781a771838173807387a187a282a1a471)) = box27686_27_gram2682_run0 := by decide +kernel

private theorem box27686_27_gram2682_run : box27686_27_gram2681_left.bind (run row27686Orientation.signs 31 0x409884a7a487807387a173814081a471873170318490984081a7a187718387a173814081847187319031803184a781a771838173807387a187a282a1a471) = box27686_27_gram2682_run0 :=
  box27686_27_gram2682_run0_eq

def box27686_27_gram2682 : Tree 12 := .close 31 0x409884a7a487807387a173814081a471873170318490984081a7a187718387a173814081847187319031803184a781a771838173807387a187a282a1a471
private theorem box27686_27_gram2682_checked : box27686_27_gram2682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2681_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2682_run (by decide +kernel)

private def box27686_27_gram2683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2681_right.bind (run row27686Orientation.signs 20 0x61a55341a62143a761a5a4515431a62143a761a5a6215471a32184a7613275a1a471a271a0516320))).map Grid.toRows)
private def box27686_27_gram2683_run0 : Option (Grid 12) := box27686_27_gram2683_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2683_run0_eq : (box27686_27_gram2681_right.bind (run row27686Orientation.signs 20 0x61a55341a62143a761a5a4515431a62143a761a5a6215471a32184a7613275a1a471a271a0516320)) = box27686_27_gram2683_run0 := by decide +kernel

private theorem box27686_27_gram2683_run : box27686_27_gram2681_right.bind (run row27686Orientation.signs 20 0x61a55341a62143a761a5a4515431a62143a761a5a6215471a32184a7613275a1a471a271a0516320) = box27686_27_gram2683_run0 :=
  box27686_27_gram2683_run0_eq

private def box27686_27_gram2683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2683_run0 0 0 3 7 (131887063181811) false).map Grid.toRows)
private def box27686_27_gram2683_left : Option (Grid 12) := box27686_27_gram2683_leftRows.map Grid.ofRows
private theorem box27686_27_gram2683_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2683_run0 0 0 3 7 (131887063181811) false = box27686_27_gram2683_left := by decide +kernel

private def box27686_27_gram2683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2683_run0 0 0 3 7 (131887063181811) true).map Grid.toRows)
private def box27686_27_gram2683_right : Option (Grid 12) := box27686_27_gram2683_rightRows.map Grid.ofRows
private theorem box27686_27_gram2683_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2683_run0 0 0 3 7 (131887063181811) true = box27686_27_gram2683_right := by decide +kernel

private def box27686_27_gram2684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2683_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621984086b996b861a59671405154315031a6218621762184a08490984043a761a5807387a282a1a451405153415431a62184a082a08490984043a761a5a0738073a45140518431543170315031a621))).map Grid.toRows)
private def box27686_27_gram2684_run0 : Option (Grid 12) := box27686_27_gram2684_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2684_run0_eq : (box27686_27_gram2683_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621984086b996b861a59671405154315031a6218621762184a08490984043a761a5807387a282a1a451405153415431a62184a082a08490984043a761a5a0738073a45140518431543170315031a621)) = box27686_27_gram2684_run0 := by decide +kernel

private def box27686_27_gram2684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2684_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621984086b996b861a5967140515431))).map Grid.toRows)
private def box27686_27_gram2684_run32 : Option (Grid 12) := box27686_27_gram2684_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2684_run32_eq : (box27686_27_gram2684_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621984086b996b861a5967140515431)) = box27686_27_gram2684_run32 := by decide +kernel

private theorem box27686_27_gram2684_run : box27686_27_gram2683_left.bind (run row27686Orientation.signs 44 0x86b996b898b696718621984086b996b861a59671405154315031a6218621762184a08490984043a761a5807387a282a1a451405153415431a62184a082a08490984043a761a5a0738073a45140518431543170315031a621) = box27686_27_gram2684_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696718621984086b996b861a59671405154315031a6218621762184a08490984043a761a5807387a282a1a451405153415431a62184a082a08490984043a761a5a0738073a45140518431543170315031a621 box27686_27_gram2684_run0_eq (box27686_27_gram2684_run32_eq)

def box27686_27_gram2684 : Tree 12 := .close 44 0x86b996b898b696718621984086b996b861a59671405154315031a6218621762184a08490984043a761a5807387a282a1a451405153415431a62184a082a08490984043a761a5a0738073a45140518431543170315031a621
private theorem box27686_27_gram2684_checked : box27686_27_gram2684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2683_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2684_run (by decide +kernel)

private def box27686_27_gram2685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2683_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_27_gram2685_run0 : Option (Grid 12) := box27686_27_gram2685_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2685_run0_eq : (box27686_27_gram2683_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_27_gram2685_run0 := by decide +kernel

private theorem box27686_27_gram2685_run : box27686_27_gram2683_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_27_gram2685_run0 :=
  box27686_27_gram2685_run0_eq

def box27686_27_gram2685 : Tree 12 := .close 2 0xa1757531
private theorem box27686_27_gram2685_checked : box27686_27_gram2685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2683_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2685_run (by decide +kernel)

def box27686_27_gram2683 : Tree 12 := .split 20 0x61a55341a62143a761a5a4515431a62143a761a5a6215471a32184a7613275a1a471a271a0516320 3 7 (131887063181811) box27686_27_gram2684 box27686_27_gram2685
private theorem box27686_27_gram2683_checked : box27686_27_gram2683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2681_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2683_run box27686_27_gram2683_left_eq box27686_27_gram2683_right_eq box27686_27_gram2684_checked box27686_27_gram2685_checked

def box27686_27_gram2681 : Tree 12 := .split 20 0x82736021502121303210703252a1a271213032102130321082302130a2739173a371327197318731 1 10 (96003797649717) box27686_27_gram2682 box27686_27_gram2683
theorem box27686_27_gram2681_checked : box27686_27_gram2681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2680_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2681_run box27686_27_gram2681_left_eq box27686_27_gram2681_right_eq box27686_27_gram2682_checked box27686_27_gram2683_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
