module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram162_left.bind (run row18909Orientation.signs 1 0x9083))).map Grid.toRows)
private def box18909_13_gram163_run0 : Option (Grid 12) := box18909_13_gram163_run0Rows.map Grid.ofRows
private theorem box18909_13_gram163_run0_eq : (box18909_13_gram162_left.bind (run row18909Orientation.signs 1 0x9083)) = box18909_13_gram163_run0 := by decide +kernel

private theorem box18909_13_gram163_run : box18909_13_gram162_left.bind (run row18909Orientation.signs 1 0x9083) = box18909_13_gram163_run0 :=
  box18909_13_gram163_run0_eq

private def box18909_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram163_run0 0 0 5 9 (129057919295978) false).map Grid.toRows)
private def box18909_13_gram163_left : Option (Grid 12) := box18909_13_gram163_leftRows.map Grid.ofRows
private theorem box18909_13_gram163_left_eq : splitChild? row18909Orientation.signs box18909_13_gram163_run0 0 0 5 9 (129057919295978) false = box18909_13_gram163_left := by decide +kernel

private def box18909_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram163_run0 0 0 5 9 (129057919295978) true).map Grid.toRows)
private def box18909_13_gram163_right : Option (Grid 12) := box18909_13_gram163_rightRows.map Grid.ofRows
private theorem box18909_13_gram163_right_eq : splitChild? row18909Orientation.signs box18909_13_gram163_run0 0 0 5 9 (129057919295978) true = box18909_13_gram163_right := by decide +kernel

private def box18909_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram163_left.bind (run row18909Orientation.signs 1 0x9130))).map Grid.toRows)
private def box18909_13_gram164_run0 : Option (Grid 12) := box18909_13_gram164_run0Rows.map Grid.ofRows
private theorem box18909_13_gram164_run0_eq : (box18909_13_gram163_left.bind (run row18909Orientation.signs 1 0x9130)) = box18909_13_gram164_run0 := by decide +kernel

private theorem box18909_13_gram164_run : box18909_13_gram163_left.bind (run row18909Orientation.signs 1 0x9130) = box18909_13_gram164_run0 :=
  box18909_13_gram164_run0_eq

private def box18909_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram164_run0 0 0 1 9 (74125413158886) false).map Grid.toRows)
private def box18909_13_gram164_left : Option (Grid 12) := box18909_13_gram164_leftRows.map Grid.ofRows
private theorem box18909_13_gram164_left_eq : splitChild? row18909Orientation.signs box18909_13_gram164_run0 0 0 1 9 (74125413158886) false = box18909_13_gram164_left := by decide +kernel

private def box18909_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram164_run0 0 0 1 9 (74125413158886) true).map Grid.toRows)
private def box18909_13_gram164_right : Option (Grid 12) := box18909_13_gram164_rightRows.map Grid.ofRows
private theorem box18909_13_gram164_right_eq : splitChild? row18909Orientation.signs box18909_13_gram164_run0 0 0 1 9 (74125413158886) true = box18909_13_gram164_right := by decide +kernel

private theorem box18909_13_gram165_run : box18909_13_gram164_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram164_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram164_left

private def box18909_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram164_left 0 0 3 9 (-163640562402262) false).map Grid.toRows)
private def box18909_13_gram165_left : Option (Grid 12) := box18909_13_gram165_leftRows.map Grid.ofRows
private theorem box18909_13_gram165_left_eq : splitChild? row18909Orientation.signs box18909_13_gram164_left 0 0 3 9 (-163640562402262) false = box18909_13_gram165_left := by decide +kernel

private def box18909_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram164_left 0 0 3 9 (-163640562402262) true).map Grid.toRows)
private def box18909_13_gram165_right : Option (Grid 12) := box18909_13_gram165_rightRows.map Grid.ofRows
private theorem box18909_13_gram165_right_eq : splitChild? row18909Orientation.signs box18909_13_gram164_left 0 0 3 9 (-163640562402262) true = box18909_13_gram165_right := by decide +kernel

private def box18909_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram165_left.bind (run row18909Orientation.signs 1 0x9831))).map Grid.toRows)
private def box18909_13_gram166_run0 : Option (Grid 12) := box18909_13_gram166_run0Rows.map Grid.ofRows
private theorem box18909_13_gram166_run0_eq : (box18909_13_gram165_left.bind (run row18909Orientation.signs 1 0x9831)) = box18909_13_gram166_run0 := by decide +kernel

private theorem box18909_13_gram166_run : box18909_13_gram165_left.bind (run row18909Orientation.signs 1 0x9831) = box18909_13_gram166_run0 :=
  box18909_13_gram166_run0_eq

def box18909_13_gram166 : Tree 12 := .close 1 0x9831
private theorem box18909_13_gram166_checked : box18909_13_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram165_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram166_run (by decide +kernel)

private theorem box18909_13_gram167_run : box18909_13_gram165_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram165_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram165_right

private def box18909_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram165_right 0 0 5 9 (99377065325190) false).map Grid.toRows)
private def box18909_13_gram167_left : Option (Grid 12) := box18909_13_gram167_leftRows.map Grid.ofRows
private theorem box18909_13_gram167_left_eq : splitChild? row18909Orientation.signs box18909_13_gram165_right 0 0 5 9 (99377065325190) false = box18909_13_gram167_left := by decide +kernel

private def box18909_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram165_right 0 0 5 9 (99377065325190) true).map Grid.toRows)
private def box18909_13_gram167_right : Option (Grid 12) := box18909_13_gram167_rightRows.map Grid.ofRows
private theorem box18909_13_gram167_right_eq : splitChild? row18909Orientation.signs box18909_13_gram165_right 0 0 5 9 (99377065325190) true = box18909_13_gram167_right := by decide +kernel

private theorem box18909_13_gram168_run : box18909_13_gram167_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram167_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram167_left

private def box18909_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram167_left 0 0 1 9 (50903852630607) false).map Grid.toRows)
private def box18909_13_gram168_left : Option (Grid 12) := box18909_13_gram168_leftRows.map Grid.ofRows
private theorem box18909_13_gram168_left_eq : splitChild? row18909Orientation.signs box18909_13_gram167_left 0 0 1 9 (50903852630607) false = box18909_13_gram168_left := by decide +kernel

private def box18909_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram167_left 0 0 1 9 (50903852630607) true).map Grid.toRows)
private def box18909_13_gram168_right : Option (Grid 12) := box18909_13_gram168_rightRows.map Grid.ofRows
private theorem box18909_13_gram168_right_eq : splitChild? row18909Orientation.signs box18909_13_gram167_left 0 0 1 9 (50903852630607) true = box18909_13_gram168_right := by decide +kernel

private def box18909_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram168_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1954391))).map Grid.toRows)
private def box18909_13_gram169_run0 : Option (Grid 12) := box18909_13_gram169_run0Rows.map Grid.ofRows
private theorem box18909_13_gram169_run0_eq : (box18909_13_gram168_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1954391)) = box18909_13_gram169_run0 := by decide +kernel

private theorem box18909_13_gram169_run : box18909_13_gram168_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1954391) = box18909_13_gram169_run0 :=
  box18909_13_gram169_run0_eq

private def box18909_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram169_run0 0 0 3 9 (-140980850685607) false).map Grid.toRows)
private def box18909_13_gram169_left : Option (Grid 12) := box18909_13_gram169_leftRows.map Grid.ofRows
private theorem box18909_13_gram169_left_eq : splitChild? row18909Orientation.signs box18909_13_gram169_run0 0 0 3 9 (-140980850685607) false = box18909_13_gram169_left := by decide +kernel

private def box18909_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram169_run0 0 0 3 9 (-140980850685607) true).map Grid.toRows)
private def box18909_13_gram169_right : Option (Grid 12) := box18909_13_gram169_rightRows.map Grid.ofRows
private theorem box18909_13_gram169_right_eq : splitChild? row18909Orientation.signs box18909_13_gram169_run0 0 0 3 9 (-140980850685607) true = box18909_13_gram169_right := by decide +kernel

private def box18909_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram169_left.bind (run row18909Orientation.signs 6 0x904343808031819340834391))).map Grid.toRows)
private def box18909_13_gram170_run0 : Option (Grid 12) := box18909_13_gram170_run0Rows.map Grid.ofRows
private theorem box18909_13_gram170_run0_eq : (box18909_13_gram169_left.bind (run row18909Orientation.signs 6 0x904343808031819340834391)) = box18909_13_gram170_run0 := by decide +kernel

private theorem box18909_13_gram170_run : box18909_13_gram169_left.bind (run row18909Orientation.signs 6 0x904343808031819340834391) = box18909_13_gram170_run0 :=
  box18909_13_gram170_run0_eq

def box18909_13_gram170 : Tree 12 := .close 6 0x904343808031819340834391
private theorem box18909_13_gram170_checked : box18909_13_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram170_run (by decide +kernel)

private def box18909_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram169_right.bind (run row18909Orientation.signs 9 0x6395639021536052905150315397759375a1))).map Grid.toRows)
private def box18909_13_gram171_run0 : Option (Grid 12) := box18909_13_gram171_run0Rows.map Grid.ofRows
private theorem box18909_13_gram171_run0_eq : (box18909_13_gram169_right.bind (run row18909Orientation.signs 9 0x6395639021536052905150315397759375a1)) = box18909_13_gram171_run0 := by decide +kernel

private theorem box18909_13_gram171_run : box18909_13_gram169_right.bind (run row18909Orientation.signs 9 0x6395639021536052905150315397759375a1) = box18909_13_gram171_run0 :=
  box18909_13_gram171_run0_eq

private def box18909_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram171_run0 0 0 5 9 (84536638339796) false).map Grid.toRows)
private def box18909_13_gram171_left : Option (Grid 12) := box18909_13_gram171_leftRows.map Grid.ofRows
private theorem box18909_13_gram171_left_eq : splitChild? row18909Orientation.signs box18909_13_gram171_run0 0 0 5 9 (84536638339796) false = box18909_13_gram171_left := by decide +kernel

private def box18909_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram171_run0 0 0 5 9 (84536638339796) true).map Grid.toRows)
private def box18909_13_gram171_right : Option (Grid 12) := box18909_13_gram171_rightRows.map Grid.ofRows
private theorem box18909_13_gram171_right_eq : splitChild? row18909Orientation.signs box18909_13_gram171_run0 0 0 5 9 (84536638339796) true = box18909_13_gram171_right := by decide +kernel

private def box18909_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram171_left.bind (run row18909Orientation.signs 32 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541a031438021303210a39753976395a19575932153814375a1a971a95140515397a19575a1a971a951a195a971b195a1956152a05265325491a291925121303210))).map Grid.toRows)
private def box18909_13_gram172_run0 : Option (Grid 12) := box18909_13_gram172_run0Rows.map Grid.ofRows
private theorem box18909_13_gram172_run0_eq : (box18909_13_gram171_left.bind (run row18909Orientation.signs 32 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541a031438021303210a39753976395a19575932153814375a1a971a95140515397a19575a1a971a951a195a971b195a1956152a05265325491a291925121303210)) = box18909_13_gram172_run0 := by decide +kernel

private def box18909_13_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram172_run0.bind (run row18909Orientation.signs 25 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541))).map Grid.toRows)
private def box18909_13_gram172_run32 : Option (Grid 12) := box18909_13_gram172_run32Rows.map Grid.ofRows
private theorem box18909_13_gram172_run32_eq : (box18909_13_gram172_run0.bind (run row18909Orientation.signs 25 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541)) = box18909_13_gram172_run32 := by decide +kernel

private theorem box18909_13_gram172_run : box18909_13_gram171_left.bind (run row18909Orientation.signs 57 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541a031438021303210a39753976395a19575932153814375a1a971a95140515397a19575a1a971a951a195a971b195a1956152a05265325491a291925121303210) = box18909_13_gram172_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541a031438021303210a39753976395a19575932153814375a1a971a95140515397a19575a1a971a951a195a971b195a1956152a05265325491a291925121303210 box18909_13_gram172_run0_eq (box18909_13_gram172_run32_eq)

private def box18909_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram172_run32 0 0 1 9 (39293072366467) false).map Grid.toRows)
private def box18909_13_gram172_left : Option (Grid 12) := box18909_13_gram172_leftRows.map Grid.ofRows
private theorem box18909_13_gram172_left_eq : splitChild? row18909Orientation.signs box18909_13_gram172_run32 0 0 1 9 (39293072366467) false = box18909_13_gram172_left := by decide +kernel

private def box18909_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram172_run32 0 0 1 9 (39293072366467) true).map Grid.toRows)
private def box18909_13_gram172_right : Option (Grid 12) := box18909_13_gram172_rightRows.map Grid.ofRows
private theorem box18909_13_gram172_right_eq : splitChild? row18909Orientation.signs box18909_13_gram172_run32 0 0 1 9 (39293072366467) true = box18909_13_gram172_right := by decide +kernel

private def box18909_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram172_left.bind (run row18909Orientation.signs 22 0x9861984186ba61baa6b8b198a8b6b986a8958695a1956195854381436532a69154914391a971a95198413210))).map Grid.toRows)
private def box18909_13_gram173_run0 : Option (Grid 12) := box18909_13_gram173_run0Rows.map Grid.ofRows
private theorem box18909_13_gram173_run0_eq : (box18909_13_gram172_left.bind (run row18909Orientation.signs 22 0x9861984186ba61baa6b8b198a8b6b986a8958695a1956195854381436532a69154914391a971a95198413210)) = box18909_13_gram173_run0 := by decide +kernel

private theorem box18909_13_gram173_run : box18909_13_gram172_left.bind (run row18909Orientation.signs 22 0x9861984186ba61baa6b8b198a8b6b986a8958695a1956195854381436532a69154914391a971a95198413210) = box18909_13_gram173_run0 :=
  box18909_13_gram173_run0_eq

def box18909_13_gram173 : Tree 12 := .close 22 0x9861984186ba61baa6b8b198a8b6b986a8958695a1956195854381436532a69154914391a971a95198413210
private theorem box18909_13_gram173_checked : box18909_13_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram173_run (by decide +kernel)

private def box18909_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram172_right.bind (run row18909Orientation.signs 26 0xb198b1a6a1956195b1926532a6b1a6916391a971b9613210b1982196b98686956395a19561956194645385438143653254914391))).map Grid.toRows)
private def box18909_13_gram174_run0 : Option (Grid 12) := box18909_13_gram174_run0Rows.map Grid.ofRows
private theorem box18909_13_gram174_run0_eq : (box18909_13_gram172_right.bind (run row18909Orientation.signs 26 0xb198b1a6a1956195b1926532a6b1a6916391a971b9613210b1982196b98686956395a19561956194645385438143653254914391)) = box18909_13_gram174_run0 := by decide +kernel

private theorem box18909_13_gram174_run : box18909_13_gram172_right.bind (run row18909Orientation.signs 26 0xb198b1a6a1956195b1926532a6b1a6916391a971b9613210b1982196b98686956395a19561956194645385438143653254914391) = box18909_13_gram174_run0 :=
  box18909_13_gram174_run0_eq

def box18909_13_gram174 : Tree 12 := .close 26 0xb198b1a6a1956195b1926532a6b1a6916391a971b9613210b1982196b98686956395a19561956194645385438143653254914391
private theorem box18909_13_gram174_checked : box18909_13_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram174_run (by decide +kernel)

def box18909_13_gram172 : Tree 12 := .split 57 0x639561952153814365322130321092a5639598532153653285312130a210321053976395a1952153653275a1a971a9518541a031438021303210a39753976395a19575932153814375a1a971a95140515397a19575a1a971a951a195a971b195a1956152a05265325491a291925121303210 1 9 (39293072366467) box18909_13_gram173 box18909_13_gram174
private theorem box18909_13_gram172_checked : box18909_13_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram171_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram172_run box18909_13_gram172_left_eq box18909_13_gram172_right_eq box18909_13_gram173_checked box18909_13_gram174_checked

private def box18909_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram171_right.bind (run row18909Orientation.signs 7 0x312032a5a231a3975397a195a951))).map Grid.toRows)
private def box18909_13_gram175_run0 : Option (Grid 12) := box18909_13_gram175_run0Rows.map Grid.ofRows
private theorem box18909_13_gram175_run0_eq : (box18909_13_gram171_right.bind (run row18909Orientation.signs 7 0x312032a5a231a3975397a195a951)) = box18909_13_gram175_run0 := by decide +kernel

private theorem box18909_13_gram175_run : box18909_13_gram171_right.bind (run row18909Orientation.signs 7 0x312032a5a231a3975397a195a951) = box18909_13_gram175_run0 :=
  box18909_13_gram175_run0_eq

def box18909_13_gram175 : Tree 12 := .close 7 0x312032a5a231a3975397a195a951
private theorem box18909_13_gram175_checked : box18909_13_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram171_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram175_run (by decide +kernel)

def box18909_13_gram171 : Tree 12 := .split 9 0x6395639021536052905150315397759375a1 5 9 (84536638339796) box18909_13_gram172 box18909_13_gram175
private theorem box18909_13_gram171_checked : box18909_13_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram171_run box18909_13_gram171_left_eq box18909_13_gram171_right_eq box18909_13_gram172_checked box18909_13_gram175_checked

def box18909_13_gram169 : Tree 12 := .split 6 0xa195a971a195a971a1954391 3 9 (-140980850685607) box18909_13_gram170 box18909_13_gram171
private theorem box18909_13_gram169_checked : box18909_13_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram168_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram169_run box18909_13_gram169_left_eq box18909_13_gram169_right_eq box18909_13_gram170_checked box18909_13_gram171_checked

private def box18909_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram168_right.bind (run row18909Orientation.signs 14 0x90315031854153415431a39781937093759154914391a97192519051))).map Grid.toRows)
private def box18909_13_gram176_run0 : Option (Grid 12) := box18909_13_gram176_run0Rows.map Grid.ofRows
private theorem box18909_13_gram176_run0_eq : (box18909_13_gram168_right.bind (run row18909Orientation.signs 14 0x90315031854153415431a39781937093759154914391a97192519051)) = box18909_13_gram176_run0 := by decide +kernel

private theorem box18909_13_gram176_run : box18909_13_gram168_right.bind (run row18909Orientation.signs 14 0x90315031854153415431a39781937093759154914391a97192519051) = box18909_13_gram176_run0 :=
  box18909_13_gram176_run0_eq

private def box18909_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram176_run0 0 0 3 9 (-140710803327539) false).map Grid.toRows)
private def box18909_13_gram176_left : Option (Grid 12) := box18909_13_gram176_leftRows.map Grid.ofRows
private theorem box18909_13_gram176_left_eq : splitChild? row18909Orientation.signs box18909_13_gram176_run0 0 0 3 9 (-140710803327539) false = box18909_13_gram176_left := by decide +kernel

private def box18909_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram176_run0 0 0 3 9 (-140710803327539) true).map Grid.toRows)
private def box18909_13_gram176_right : Option (Grid 12) := box18909_13_gram176_rightRows.map Grid.ofRows
private theorem box18909_13_gram176_right_eq : splitChild? row18909Orientation.signs box18909_13_gram176_run0 0 0 3 9 (-140710803327539) true = box18909_13_gram176_right := by decide +kernel

private def box18909_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram176_left.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_13_gram177_run0 : Option (Grid 12) := box18909_13_gram177_run0Rows.map Grid.ofRows
private theorem box18909_13_gram177_run0_eq : (box18909_13_gram176_left.bind (run row18909Orientation.signs 1 0x9531)) = box18909_13_gram177_run0 := by decide +kernel

private theorem box18909_13_gram177_run : box18909_13_gram176_left.bind (run row18909Orientation.signs 1 0x9531) = box18909_13_gram177_run0 :=
  box18909_13_gram177_run0_eq

def box18909_13_gram177 : Tree 12 := .close 1 0x9531
private theorem box18909_13_gram177_checked : box18909_13_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram177_run (by decide +kernel)

private def box18909_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram176_right.bind (run row18909Orientation.signs 32 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a9716451213032106395a1956194215361526532639021303210639564532153605265326391a97143515031639021303210a195a975619475932153605253919031729021303210))).map Grid.toRows)
private def box18909_13_gram178_run0 : Option (Grid 12) := box18909_13_gram178_run0Rows.map Grid.ofRows
private theorem box18909_13_gram178_run0_eq : (box18909_13_gram176_right.bind (run row18909Orientation.signs 32 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a9716451213032106395a1956194215361526532639021303210639564532153605265326391a97143515031639021303210a195a975619475932153605253919031729021303210)) = box18909_13_gram178_run0 := by decide +kernel

private def box18909_13_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram178_run0.bind (run row18909Orientation.signs 32 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a971645121303210))).map Grid.toRows)
private def box18909_13_gram178_run32 : Option (Grid 12) := box18909_13_gram178_run32Rows.map Grid.ofRows
private theorem box18909_13_gram178_run32_eq : (box18909_13_gram178_run0.bind (run row18909Orientation.signs 32 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a971645121303210)) = box18909_13_gram178_run32 := by decide +kernel

private def box18909_13_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram178_run32.bind (run row18909Orientation.signs 32 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a1952153653221303210))).map Grid.toRows)
private def box18909_13_gram178_run64 : Option (Grid 12) := box18909_13_gram178_run64Rows.map Grid.ofRows
private theorem box18909_13_gram178_run64_eq : (box18909_13_gram178_run32.bind (run row18909Orientation.signs 32 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a1952153653221303210)) = box18909_13_gram178_run64 := by decide +kernel

private def box18909_13_gram178_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram178_run64.bind (run row18909Orientation.signs 3 0x72a56395a195))).map Grid.toRows)
private def box18909_13_gram178_run96 : Option (Grid 12) := box18909_13_gram178_run96Rows.map Grid.ofRows
private theorem box18909_13_gram178_run96_eq : (box18909_13_gram178_run64.bind (run row18909Orientation.signs 3 0x72a56395a195)) = box18909_13_gram178_run96 := by decide +kernel

private theorem box18909_13_gram178_run : box18909_13_gram176_right.bind (run row18909Orientation.signs 99 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a9716451213032106395a1956194215361526532639021303210639564532153605265326391a97143515031639021303210a195a975619475932153605253919031729021303210) = box18909_13_gram178_run96 :=
  run_from_eq row18909Orientation.signs 32 67 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a9716451213032106395a1956194215361526532639021303210639564532153605265326391a97143515031639021303210a195a975619475932153605253919031729021303210 box18909_13_gram178_run0_eq (run_from_eq row18909Orientation.signs 32 35 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a971645121303210 box18909_13_gram178_run32_eq (run_from_eq row18909Orientation.signs 32 3 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a1952153653221303210 box18909_13_gram178_run64_eq (box18909_13_gram178_run96_eq)))

private def box18909_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram178_run96 0 0 5 9 (84536638339796) false).map Grid.toRows)
private def box18909_13_gram178_left : Option (Grid 12) := box18909_13_gram178_leftRows.map Grid.ofRows
private theorem box18909_13_gram178_left_eq : splitChild? row18909Orientation.signs box18909_13_gram178_run96 0 0 5 9 (84536638339796) false = box18909_13_gram178_left := by decide +kernel

private def box18909_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram178_run96 0 0 5 9 (84536638339796) true).map Grid.toRows)
private def box18909_13_gram178_right : Option (Grid 12) := box18909_13_gram178_rightRows.map Grid.ofRows
private theorem box18909_13_gram178_right_eq : splitChild? row18909Orientation.signs box18909_13_gram178_run96 0 0 5 9 (84536638339796) true = box18909_13_gram178_right := by decide +kernel

private def box18909_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram178_left.bind (run row18909Orientation.signs 17 0x61bab198b986a6958695b195a1956195a9539853915353626532859165915391a971))).map Grid.toRows)
private def box18909_13_gram179_run0 : Option (Grid 12) := box18909_13_gram179_run0Rows.map Grid.ofRows
private theorem box18909_13_gram179_run0_eq : (box18909_13_gram178_left.bind (run row18909Orientation.signs 17 0x61bab198b986a6958695b195a1956195a9539853915353626532859165915391a971)) = box18909_13_gram179_run0 := by decide +kernel

private theorem box18909_13_gram179_run : box18909_13_gram178_left.bind (run row18909Orientation.signs 17 0x61bab198b986a6958695b195a1956195a9539853915353626532859165915391a971) = box18909_13_gram179_run0 :=
  box18909_13_gram179_run0_eq

def box18909_13_gram179 : Tree 12 := .close 17 0x61bab198b986a6958695b195a1956195a9539853915353626532859165915391a971
private theorem box18909_13_gram179_checked : box18909_13_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram178_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram179_run (by decide +kernel)

private def box18909_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram178_right.bind (run row18909Orientation.signs 32 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310a21032105397b98686956395a19598532153a052653275a1a971a2718541a03121303210539772a56395a1952153a052653275a17691859154915391a971a271))).map Grid.toRows)
private def box18909_13_gram180_run0 : Option (Grid 12) := box18909_13_gram180_run0Rows.map Grid.ofRows
private theorem box18909_13_gram180_run0_eq : (box18909_13_gram178_right.bind (run row18909Orientation.signs 32 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310a21032105397b98686956395a19598532153a052653275a1a971a2718541a03121303210539772a56395a1952153a052653275a17691859154915391a971a271)) = box18909_13_gram180_run0 := by decide +kernel

private def box18909_13_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram180_run0.bind (run row18909Orientation.signs 32 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310))).map Grid.toRows)
private def box18909_13_gram180_run32 : Option (Grid 12) := box18909_13_gram180_run32Rows.map Grid.ofRows
private theorem box18909_13_gram180_run32_eq : (box18909_13_gram180_run0.bind (run row18909Orientation.signs 32 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310)) = box18909_13_gram180_run32 := by decide +kernel

private def box18909_13_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram180_run32.bind (run row18909Orientation.signs 28 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a052))).map Grid.toRows)
private def box18909_13_gram180_run64 : Option (Grid 12) := box18909_13_gram180_run64Rows.map Grid.ofRows
private theorem box18909_13_gram180_run64_eq : (box18909_13_gram180_run32.bind (run row18909Orientation.signs 28 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a052)) = box18909_13_gram180_run64 := by decide +kernel

private theorem box18909_13_gram180_run : box18909_13_gram178_right.bind (run row18909Orientation.signs 92 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310a21032105397b98686956395a19598532153a052653275a1a971a2718541a03121303210539772a56395a1952153a052653275a17691859154915391a971a271) = box18909_13_gram180_run64 :=
  run_from_eq row18909Orientation.signs 32 60 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310a21032105397b98686956395a19598532153a052653275a1a971a2718541a03121303210539772a56395a1952153a052653275a17691859154915391a971a271 box18909_13_gram180_run0_eq (run_from_eq row18909Orientation.signs 32 28 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310 box18909_13_gram180_run32_eq (box18909_13_gram180_run64_eq))

def box18909_13_gram180 : Tree 12 := .close 92 0xb0989853b0626052653260a1a691b291b961926190518541a0315031a621617021303210b198539754962196b98692a5a9739853a253a0526052653275a170a1a691926150312130a310a210321053978695769564956395b195a195619575937093a97398532153a052653275a16051a03150312130a310a21032105397b98686956395a19598532153a052653275a1a971a2718541a03121303210539772a56395a1952153a052653275a17691859154915391a971a271
private theorem box18909_13_gram180_checked : box18909_13_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram178_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram180_run (by decide +kernel)

def box18909_13_gram178 : Tree 12 := .split 99 0x72a56395a19561957293653275a1a971926132106395a195619521536532a9716395a1956532a971213032106395a19521536532a971213032106395a19521536532213032106395925321536532213032106395a265215365326391a971213032106395a195619421536532645121303210639561942153615265326391a9716451213032106395a1956194215361526532639021303210639564532153605265326391a97143515031639021303210a195a975619475932153605253919031729021303210 5 9 (84536638339796) box18909_13_gram179 box18909_13_gram180
private theorem box18909_13_gram178_checked : box18909_13_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram176_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram178_run box18909_13_gram178_left_eq box18909_13_gram178_right_eq box18909_13_gram179_checked box18909_13_gram180_checked

def box18909_13_gram176 : Tree 12 := .split 14 0x90315031854153415431a39781937093759154914391a97192519051 3 9 (-140710803327539) box18909_13_gram177 box18909_13_gram178
private theorem box18909_13_gram176_checked : box18909_13_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram168_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram176_run box18909_13_gram176_left_eq box18909_13_gram176_right_eq box18909_13_gram177_checked box18909_13_gram178_checked

def box18909_13_gram168 : Tree 12 := .split 0 0x0 1 9 (50903852630607) box18909_13_gram169 box18909_13_gram176
private theorem box18909_13_gram168_checked : box18909_13_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram167_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram168_run box18909_13_gram168_left_eq box18909_13_gram168_right_eq box18909_13_gram169_checked box18909_13_gram176_checked

private def box18909_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram167_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_13_gram181_run0 : Option (Grid 12) := box18909_13_gram181_run0Rows.map Grid.ofRows
private theorem box18909_13_gram181_run0_eq : (box18909_13_gram167_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a951a195a971a951a195)) = box18909_13_gram181_run0 := by decide +kernel

private theorem box18909_13_gram181_run : box18909_13_gram167_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a951a195a971a951a195) = box18909_13_gram181_run0 :=
  box18909_13_gram181_run0_eq

private def box18909_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram181_run0 0 0 1 9 (50903852630607) false).map Grid.toRows)
private def box18909_13_gram181_left : Option (Grid 12) := box18909_13_gram181_leftRows.map Grid.ofRows
private theorem box18909_13_gram181_left_eq : splitChild? row18909Orientation.signs box18909_13_gram181_run0 0 0 1 9 (50903852630607) false = box18909_13_gram181_left := by decide +kernel

private def box18909_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram181_run0 0 0 1 9 (50903852630607) true).map Grid.toRows)
private def box18909_13_gram181_right : Option (Grid 12) := box18909_13_gram181_rightRows.map Grid.ofRows
private theorem box18909_13_gram181_right_eq : splitChild? row18909Orientation.signs box18909_13_gram181_run0 0 0 1 9 (50903852630607) true = box18909_13_gram181_right := by decide +kernel

private def box18909_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram181_left.bind (run row18909Orientation.signs 17 0x10a3a352a052a291a971a03121303210a397a1952195a352a052a291a971a9519251))).map Grid.toRows)
private def box18909_13_gram182_run0 : Option (Grid 12) := box18909_13_gram182_run0Rows.map Grid.ofRows
private theorem box18909_13_gram182_run0_eq : (box18909_13_gram181_left.bind (run row18909Orientation.signs 17 0x10a3a352a052a291a971a03121303210a397a1952195a352a052a291a971a9519251)) = box18909_13_gram182_run0 := by decide +kernel

private theorem box18909_13_gram182_run : box18909_13_gram181_left.bind (run row18909Orientation.signs 17 0x10a3a352a052a291a971a03121303210a397a1952195a352a052a291a971a9519251) = box18909_13_gram182_run0 :=
  box18909_13_gram182_run0_eq

def box18909_13_gram182 : Tree 12 := .close 17 0x10a3a352a052a291a971a03121303210a397a1952195a352a052a291a971a9519251
private theorem box18909_13_gram182_checked : box18909_13_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram182_run (by decide +kernel)

private def box18909_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram181_right.bind (run row18909Orientation.signs 32 0x50212130321032a52153a2103210a39753972153a05275a1a951a031a210a3975397a195a05275a1a971a951a231a031a397a195a971a951a097a19570937591a971a9519031))).map Grid.toRows)
private def box18909_13_gram183_run0 : Option (Grid 12) := box18909_13_gram183_run0Rows.map Grid.ofRows
private theorem box18909_13_gram183_run0_eq : (box18909_13_gram181_right.bind (run row18909Orientation.signs 32 0x50212130321032a52153a2103210a39753972153a05275a1a951a031a210a3975397a195a05275a1a971a951a231a031a397a195a971a951a097a19570937591a971a9519031)) = box18909_13_gram183_run0 := by decide +kernel

private def box18909_13_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram183_run0.bind (run row18909Orientation.signs 3 0x502121303210))).map Grid.toRows)
private def box18909_13_gram183_run32 : Option (Grid 12) := box18909_13_gram183_run32Rows.map Grid.ofRows
private theorem box18909_13_gram183_run32_eq : (box18909_13_gram183_run0.bind (run row18909Orientation.signs 3 0x502121303210)) = box18909_13_gram183_run32 := by decide +kernel

private theorem box18909_13_gram183_run : box18909_13_gram181_right.bind (run row18909Orientation.signs 35 0x50212130321032a52153a2103210a39753972153a05275a1a951a031a210a3975397a195a05275a1a971a951a231a031a397a195a971a951a097a19570937591a971a9519031) = box18909_13_gram183_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x50212130321032a52153a2103210a39753972153a05275a1a951a031a210a3975397a195a05275a1a971a951a231a031a397a195a971a951a097a19570937591a971a9519031 box18909_13_gram183_run0_eq (box18909_13_gram183_run32_eq)

def box18909_13_gram183 : Tree 12 := .close 35 0x50212130321032a52153a2103210a39753972153a05275a1a951a031a210a3975397a195a05275a1a971a951a231a031a397a195a971a951a097a19570937591a971a9519031
private theorem box18909_13_gram183_checked : box18909_13_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram181_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram183_run (by decide +kernel)

def box18909_13_gram181 : Tree 12 := .split 9 0xa195a971a195a971a951a195a971a951a195 1 9 (50903852630607) box18909_13_gram182 box18909_13_gram183
private theorem box18909_13_gram181_checked : box18909_13_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram167_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram181_run box18909_13_gram181_left_eq box18909_13_gram181_right_eq box18909_13_gram182_checked box18909_13_gram183_checked

def box18909_13_gram167 : Tree 12 := .split 0 0x0 5 9 (99377065325190) box18909_13_gram168 box18909_13_gram181
private theorem box18909_13_gram167_checked : box18909_13_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram167_run box18909_13_gram167_left_eq box18909_13_gram167_right_eq box18909_13_gram168_checked box18909_13_gram181_checked

def box18909_13_gram165 : Tree 12 := .split 0 0x0 3 9 (-163640562402262) box18909_13_gram166 box18909_13_gram167
private theorem box18909_13_gram165_checked : box18909_13_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram165_run box18909_13_gram165_left_eq box18909_13_gram165_right_eq box18909_13_gram166_checked box18909_13_gram167_checked

private def box18909_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram164_right.bind (run row18909Orientation.signs 32 0x40b8b498409660946453b0626052653254915391b29198319031503140316390913021303210b19860986395b0958694b9a3918392532153605253915091938143819831903180319130a3978193a971935195319031))).map Grid.toRows)
private def box18909_13_gram184_run0 : Option (Grid 12) := box18909_13_gram184_run0Rows.map Grid.ofRows
private theorem box18909_13_gram184_run0_eq : (box18909_13_gram164_right.bind (run row18909Orientation.signs 32 0x40b8b498409660946453b0626052653254915391b29198319031503140316390913021303210b19860986395b0958694b9a3918392532153605253915091938143819831903180319130a3978193a971935195319031)) = box18909_13_gram184_run0 := by decide +kernel

private def box18909_13_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram184_run0.bind (run row18909Orientation.signs 11 0x40b8b498409660946453b0626052653254915391b291))).map Grid.toRows)
private def box18909_13_gram184_run32 : Option (Grid 12) := box18909_13_gram184_run32Rows.map Grid.ofRows
private theorem box18909_13_gram184_run32_eq : (box18909_13_gram184_run0.bind (run row18909Orientation.signs 11 0x40b8b498409660946453b0626052653254915391b291)) = box18909_13_gram184_run32 := by decide +kernel

private theorem box18909_13_gram184_run : box18909_13_gram164_right.bind (run row18909Orientation.signs 43 0x40b8b498409660946453b0626052653254915391b29198319031503140316390913021303210b19860986395b0958694b9a3918392532153605253915091938143819831903180319130a3978193a971935195319031) = box18909_13_gram184_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x40b8b498409660946453b0626052653254915391b29198319031503140316390913021303210b19860986395b0958694b9a3918392532153605253915091938143819831903180319130a3978193a971935195319031 box18909_13_gram184_run0_eq (box18909_13_gram184_run32_eq)

def box18909_13_gram184 : Tree 12 := .close 43 0x40b8b498409660946453b0626052653254915391b29198319031503140316390913021303210b19860986395b0958694b9a3918392532153605253915091938143819831903180319130a3978193a971935195319031
private theorem box18909_13_gram184_checked : box18909_13_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram164_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram184_run (by decide +kernel)

def box18909_13_gram164 : Tree 12 := .split 1 0x9130 1 9 (74125413158886) box18909_13_gram165 box18909_13_gram184
private theorem box18909_13_gram164_checked : box18909_13_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram163_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram164_run box18909_13_gram164_left_eq box18909_13_gram164_right_eq box18909_13_gram165_checked box18909_13_gram184_checked

private def box18909_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram163_right.bind (run row18909Orientation.signs 3 0x913063959253))).map Grid.toRows)
private def box18909_13_gram185_run0 : Option (Grid 12) := box18909_13_gram185_run0Rows.map Grid.ofRows
private theorem box18909_13_gram185_run0_eq : (box18909_13_gram163_right.bind (run row18909Orientation.signs 3 0x913063959253)) = box18909_13_gram185_run0 := by decide +kernel

private theorem box18909_13_gram185_run : box18909_13_gram163_right.bind (run row18909Orientation.signs 3 0x913063959253) = box18909_13_gram185_run0 :=
  box18909_13_gram185_run0_eq

private def box18909_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram185_run0 0 0 1 9 (74103237538467) false).map Grid.toRows)
private def box18909_13_gram185_left : Option (Grid 12) := box18909_13_gram185_leftRows.map Grid.ofRows
private theorem box18909_13_gram185_left_eq : splitChild? row18909Orientation.signs box18909_13_gram185_run0 0 0 1 9 (74103237538467) false = box18909_13_gram185_left := by decide +kernel

private def box18909_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram185_run0 0 0 1 9 (74103237538467) true).map Grid.toRows)
private def box18909_13_gram185_right : Option (Grid 12) := box18909_13_gram185_rightRows.map Grid.ofRows
private theorem box18909_13_gram185_right_eq : splitChild? row18909Orientation.signs box18909_13_gram185_run0 0 0 1 9 (74103237538467) true = box18909_13_gram185_right := by decide +kernel

private theorem box18909_13_gram186_run : box18909_13_gram185_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram185_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram185_left

private def box18909_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram185_left 0 0 3 9 (-163640562402262) false).map Grid.toRows)
private def box18909_13_gram186_left : Option (Grid 12) := box18909_13_gram186_leftRows.map Grid.ofRows
private theorem box18909_13_gram186_left_eq : splitChild? row18909Orientation.signs box18909_13_gram185_left 0 0 3 9 (-163640562402262) false = box18909_13_gram186_left := by decide +kernel

private def box18909_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram185_left 0 0 3 9 (-163640562402262) true).map Grid.toRows)
private def box18909_13_gram186_right : Option (Grid 12) := box18909_13_gram186_rightRows.map Grid.ofRows
private theorem box18909_13_gram186_right_eq : splitChild? row18909Orientation.signs box18909_13_gram185_left 0 0 3 9 (-163640562402262) true = box18909_13_gram186_right := by decide +kernel

private def box18909_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram186_left.bind (run row18909Orientation.signs 1 0x9831))).map Grid.toRows)
private def box18909_13_gram187_run0 : Option (Grid 12) := box18909_13_gram187_run0Rows.map Grid.ofRows
private theorem box18909_13_gram187_run0_eq : (box18909_13_gram186_left.bind (run row18909Orientation.signs 1 0x9831)) = box18909_13_gram187_run0 := by decide +kernel

private theorem box18909_13_gram187_run : box18909_13_gram186_left.bind (run row18909Orientation.signs 1 0x9831) = box18909_13_gram187_run0 :=
  box18909_13_gram187_run0_eq

def box18909_13_gram187 : Tree 12 := .close 1 0x9831
private theorem box18909_13_gram187_checked : box18909_13_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram186_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram187_run (by decide +kernel)

private def box18909_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram186_right.bind (run row18909Orientation.signs 32 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a19561952195615295326591213032102195615295326591a95121303210619521956152953265917290213032102195a175709361529532659192519051213032106195219561529532))).map Grid.toRows)
private def box18909_13_gram188_run0 : Option (Grid 12) := box18909_13_gram188_run0Rows.map Grid.ofRows
private theorem box18909_13_gram188_run0_eq : (box18909_13_gram186_right.bind (run row18909Orientation.signs 32 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a19561952195615295326591213032102195615295326591a95121303210619521956152953265917290213032102195a175709361529532659192519051213032106195219561529532)) = box18909_13_gram188_run0 := by decide +kernel

private def box18909_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram188_run0.bind (run row18909Orientation.signs 31 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a1956195219561529532))).map Grid.toRows)
private def box18909_13_gram188_run32 : Option (Grid 12) := box18909_13_gram188_run32Rows.map Grid.ofRows
private theorem box18909_13_gram188_run32_eq : (box18909_13_gram188_run0.bind (run row18909Orientation.signs 31 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a1956195219561529532)) = box18909_13_gram188_run32 := by decide +kernel

private theorem box18909_13_gram188_run : box18909_13_gram186_right.bind (run row18909Orientation.signs 63 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a19561952195615295326591213032102195615295326591a95121303210619521956152953265917290213032102195a175709361529532659192519051213032106195219561529532) = box18909_13_gram188_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a19561952195615295326591213032102195615295326591a95121303210619521956152953265917290213032102195a175709361529532659192519051213032106195219561529532 box18909_13_gram188_run0_eq (box18909_13_gram188_run32_eq)

def box18909_13_gram188 : Tree 12 := .close 63 0x329772a5a265a653a253925353626532756163203210a3972153536221303210215353626152605275916591a951502121303210a19561952195615295326591213032102195615295326591a95121303210619521956152953265917290213032102195a175709361529532659192519051213032106195219561529532
private theorem box18909_13_gram188_checked : box18909_13_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram186_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram188_run (by decide +kernel)

def box18909_13_gram186 : Tree 12 := .split 0 0x0 3 9 (-163640562402262) box18909_13_gram187 box18909_13_gram188
private theorem box18909_13_gram186_checked : box18909_13_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram185_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram186_run box18909_13_gram186_left_eq box18909_13_gram186_right_eq box18909_13_gram187_checked box18909_13_gram188_checked

private def box18909_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram185_right.bind (run row18909Orientation.signs 32 0xb062605250212190913092b86598b29882b6b98686946094b084b291b0818541983190314031869082909130b4986498b1988694b9a3938143819251983190318031869091309310a3978193a971983190319321))).map Grid.toRows)
private def box18909_13_gram189_run0 : Option (Grid 12) := box18909_13_gram189_run0Rows.map Grid.ofRows
private theorem box18909_13_gram189_run0_eq : (box18909_13_gram185_right.bind (run row18909Orientation.signs 32 0xb062605250212190913092b86598b29882b6b98686946094b084b291b0818541983190314031869082909130b4986498b1988694b9a3938143819251983190318031869091309310a3978193a971983190319321)) = box18909_13_gram189_run0 := by decide +kernel

private def box18909_13_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram189_run0.bind (run row18909Orientation.signs 10 0xb062605250212190913092b86598b29882b6b986))).map Grid.toRows)
private def box18909_13_gram189_run32 : Option (Grid 12) := box18909_13_gram189_run32Rows.map Grid.ofRows
private theorem box18909_13_gram189_run32_eq : (box18909_13_gram189_run0.bind (run row18909Orientation.signs 10 0xb062605250212190913092b86598b29882b6b986)) = box18909_13_gram189_run32 := by decide +kernel

private theorem box18909_13_gram189_run : box18909_13_gram185_right.bind (run row18909Orientation.signs 42 0xb062605250212190913092b86598b29882b6b98686946094b084b291b0818541983190314031869082909130b4986498b1988694b9a3938143819251983190318031869091309310a3978193a971983190319321) = box18909_13_gram189_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0xb062605250212190913092b86598b29882b6b98686946094b084b291b0818541983190314031869082909130b4986498b1988694b9a3938143819251983190318031869091309310a3978193a971983190319321 box18909_13_gram189_run0_eq (box18909_13_gram189_run32_eq)

def box18909_13_gram189 : Tree 12 := .close 42 0xb062605250212190913092b86598b29882b6b98686946094b084b291b0818541983190314031869082909130b4986498b1988694b9a3938143819251983190318031869091309310a3978193a971983190319321
private theorem box18909_13_gram189_checked : box18909_13_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram185_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram189_run (by decide +kernel)

def box18909_13_gram185 : Tree 12 := .split 3 0x913063959253 1 9 (74103237538467) box18909_13_gram186 box18909_13_gram189
private theorem box18909_13_gram185_checked : box18909_13_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram163_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram185_run box18909_13_gram185_left_eq box18909_13_gram185_right_eq box18909_13_gram186_checked box18909_13_gram189_checked

def box18909_13_gram163 : Tree 12 := .split 1 0x9083 5 9 (129057919295978) box18909_13_gram164 box18909_13_gram185
theorem box18909_13_gram163_checked : box18909_13_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram162_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram163_run box18909_13_gram163_left_eq box18909_13_gram163_right_eq box18909_13_gram164_checked box18909_13_gram185_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
