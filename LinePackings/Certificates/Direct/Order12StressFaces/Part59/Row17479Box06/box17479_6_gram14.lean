module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box06.Bounds

/-! # Gram checks for row 17479 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram0_right.bind (run row17479Orientation.signs 6 0x21303210213032102185b581))).map Grid.toRows)
private def box17479_6_gram14_run0 : Option (Grid 12) := box17479_6_gram14_run0Rows.map Grid.ofRows
private theorem box17479_6_gram14_run0_eq : (box17479_6_gram0_right.bind (run row17479Orientation.signs 6 0x21303210213032102185b581)) = box17479_6_gram14_run0 := by decide +kernel

private theorem box17479_6_gram14_run : box17479_6_gram0_right.bind (run row17479Orientation.signs 6 0x21303210213032102185b581) = box17479_6_gram14_run0 :=
  box17479_6_gram14_run0_eq

private def box17479_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram14_run0 0 0 0 5 (117659522756926) false).map Grid.toRows)
private def box17479_6_gram14_left : Option (Grid 12) := box17479_6_gram14_leftRows.map Grid.ofRows
private theorem box17479_6_gram14_left_eq : splitChild? row17479Orientation.signs box17479_6_gram14_run0 0 0 0 5 (117659522756926) false = box17479_6_gram14_left := by decide +kernel

private def box17479_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram14_run0 0 0 0 5 (117659522756926) true).map Grid.toRows)
private def box17479_6_gram14_right : Option (Grid 12) := box17479_6_gram14_rightRows.map Grid.ofRows
private theorem box17479_6_gram14_right_eq : splitChild? row17479Orientation.signs box17479_6_gram14_run0 0 0 0 5 (117659522756926) true = box17479_6_gram14_right := by decide +kernel

private def box17479_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram14_left.bind (run row17479Orientation.signs 2 0x40515120))).map Grid.toRows)
private def box17479_6_gram15_run0 : Option (Grid 12) := box17479_6_gram15_run0Rows.map Grid.ofRows
private theorem box17479_6_gram15_run0_eq : (box17479_6_gram14_left.bind (run row17479Orientation.signs 2 0x40515120)) = box17479_6_gram15_run0 := by decide +kernel

private theorem box17479_6_gram15_run : box17479_6_gram14_left.bind (run row17479Orientation.signs 2 0x40515120) = box17479_6_gram15_run0 :=
  box17479_6_gram15_run0_eq

private def box17479_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram15_run0 0 0 0 5 (76859693571914) false).map Grid.toRows)
private def box17479_6_gram15_left : Option (Grid 12) := box17479_6_gram15_leftRows.map Grid.ofRows
private theorem box17479_6_gram15_left_eq : splitChild? row17479Orientation.signs box17479_6_gram15_run0 0 0 0 5 (76859693571914) false = box17479_6_gram15_left := by decide +kernel

private def box17479_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram15_run0 0 0 0 5 (76859693571914) true).map Grid.toRows)
private def box17479_6_gram15_right : Option (Grid 12) := box17479_6_gram15_rightRows.map Grid.ofRows
private theorem box17479_6_gram15_right_eq : splitChild? row17479Orientation.signs box17479_6_gram15_run0 0 0 0 5 (76859693571914) true = box17479_6_gram15_right := by decide +kernel

private def box17479_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram15_left.bind (run row17479Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box17479_6_gram16_run0 : Option (Grid 12) := box17479_6_gram16_run0Rows.map Grid.ofRows
private theorem box17479_6_gram16_run0_eq : (box17479_6_gram15_left.bind (run row17479Orientation.signs 2 0x31202150)) = box17479_6_gram16_run0 := by decide +kernel

private theorem box17479_6_gram16_run : box17479_6_gram15_left.bind (run row17479Orientation.signs 2 0x31202150) = box17479_6_gram16_run0 :=
  box17479_6_gram16_run0_eq

def box17479_6_gram16 : Tree 12 := .close 2 0x31202150
private theorem box17479_6_gram16_checked : box17479_6_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box17479_6_gram16_run (by decide +kernel)

private def box17479_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram15_right.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b3827382a07287b1b27195602130712051203210a297b28787958695a29570959075975092502130321097a570959265956095402130321060524051946021505310))).map Grid.toRows)
private def box17479_6_gram17_run0 : Option (Grid 12) := box17479_6_gram17_run0Rows.map Grid.ofRows
private theorem box17479_6_gram17_run0_eq : (box17479_6_gram15_right.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b3827382a07287b1b27195602130712051203210a297b28787958695a29570959075975092502130321097a570959265956095402130321060524051946021505310)) = box17479_6_gram17_run0 := by decide +kernel

private def box17479_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram17_run0.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b382))).map Grid.toRows)
private def box17479_6_gram17_run32 : Option (Grid 12) := box17479_6_gram17_run32Rows.map Grid.ofRows
private theorem box17479_6_gram17_run32_eq : (box17479_6_gram17_run0.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b382)) = box17479_6_gram17_run32 := by decide +kernel

private def box17479_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram17_run32.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750))).map Grid.toRows)
private def box17479_6_gram17_run64 : Option (Grid 12) := box17479_6_gram17_run64Rows.map Grid.ofRows
private theorem box17479_6_gram17_run64_eq : (box17479_6_gram17_run32.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750)) = box17479_6_gram17_run64 := by decide +kernel

private def box17479_6_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram17_run64.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065))).map Grid.toRows)
private def box17479_6_gram17_run96 : Option (Grid 12) := box17479_6_gram17_run96Rows.map Grid.ofRows
private theorem box17479_6_gram17_run96_eq : (box17479_6_gram17_run64.bind (run row17479Orientation.signs 32 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065)) = box17479_6_gram17_run96 := by decide +kernel

private def box17479_6_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram17_run96.bind (run row17479Orientation.signs 27 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560))).map Grid.toRows)
private def box17479_6_gram17_run128 : Option (Grid 12) := box17479_6_gram17_run128Rows.map Grid.ofRows
private theorem box17479_6_gram17_run128_eq : (box17479_6_gram17_run96.bind (run row17479Orientation.signs 27 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560)) = box17479_6_gram17_run128 := by decide +kernel

private theorem box17479_6_gram17_run : box17479_6_gram15_right.bind (run row17479Orientation.signs 155 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b3827382a07287b1b27195602130712051203210a297b28787958695a29570959075975092502130321097a570959265956095402130321060524051946021505310) = box17479_6_gram17_run128 :=
  run_from_eq row17479Orientation.signs 32 123 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b3827382a07287b1b27195602130712051203210a297b28787958695a29570959075975092502130321097a570959265956095402130321060524051946021505310 box17479_6_gram17_run0_eq (run_from_eq row17479Orientation.signs 32 91 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b382 box17479_6_gram17_run32_eq (run_from_eq row17479Orientation.signs 32 59 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750 box17479_6_gram17_run64_eq (run_from_eq row17479Orientation.signs 32 27 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065 box17479_6_gram17_run96_eq (box17479_6_gram17_run128_eq))))

def box17479_6_gram17 : Tree 12 := .close 155 0x60a7a09676a5a685a865a8b276a2ba32a6907590a560b2a7a28797a5ba85a0759075a865a2658265a6b4b382b681a6907590a5609560a650a8b7b6a7b2a797a586a5a0957095ba85a0759075a8656152a83286a0a6907590a560956076a9a8b7a29797a5a395a0957095ba85a0759075a26592658065a8328732803287b186a0a6907590a56095609750a650712051203210a8b7a29797a5a3957395a0957095ba85b685a07590759265759273829231a56095609750a650a8b797a5a095709590759265ba32a83287329132803287b19231a690956076509130213071203210a29797a5a3957395a09570959175a07590759265b3827382a07287b1b27195602130712051203210a297b28787958695a29570959075975092502130321097a570959265956095402130321060524051946021505310
private theorem box17479_6_gram17_checked : box17479_6_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box17479_6_gram17_run (by decide +kernel)

def box17479_6_gram15 : Tree 12 := .split 2 0x40515120 0 5 (76859693571914) box17479_6_gram16 box17479_6_gram17
private theorem box17479_6_gram15_checked : box17479_6_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box17479_6_gram15_run box17479_6_gram15_left_eq box17479_6_gram15_right_eq box17479_6_gram16_checked box17479_6_gram17_checked

private theorem box17479_6_gram18_run : box17479_6_gram14_right.bind (run row17479Orientation.signs 0 0x0) = box17479_6_gram14_right :=
  run_from_zero row17479Orientation.signs 0 box17479_6_gram14_right

private def box17479_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram14_right 0 0 0 5 (161863636092298) false).map Grid.toRows)
private def box17479_6_gram18_left : Option (Grid 12) := box17479_6_gram18_leftRows.map Grid.ofRows
private theorem box17479_6_gram18_left_eq : splitChild? row17479Orientation.signs box17479_6_gram14_right 0 0 0 5 (161863636092298) false = box17479_6_gram18_left := by decide +kernel

private def box17479_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram14_right 0 0 0 5 (161863636092298) true).map Grid.toRows)
private def box17479_6_gram18_right : Option (Grid 12) := box17479_6_gram18_rightRows.map Grid.ofRows
private theorem box17479_6_gram18_right_eq : splitChild? row17479Orientation.signs box17479_6_gram14_right 0 0 0 5 (161863636092298) true = box17479_6_gram18_right := by decide +kernel

private def box17479_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram18_left.bind (run row17479Orientation.signs 2 0x60525310))).map Grid.toRows)
private def box17479_6_gram19_run0 : Option (Grid 12) := box17479_6_gram19_run0Rows.map Grid.ofRows
private theorem box17479_6_gram19_run0_eq : (box17479_6_gram18_left.bind (run row17479Orientation.signs 2 0x60525310)) = box17479_6_gram19_run0 := by decide +kernel

private theorem box17479_6_gram19_run : box17479_6_gram18_left.bind (run row17479Orientation.signs 2 0x60525310) = box17479_6_gram19_run0 :=
  box17479_6_gram19_run0_eq

private def box17479_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram19_run0 0 0 1 5 (152094028948712) false).map Grid.toRows)
private def box17479_6_gram19_left : Option (Grid 12) := box17479_6_gram19_leftRows.map Grid.ofRows
private theorem box17479_6_gram19_left_eq : splitChild? row17479Orientation.signs box17479_6_gram19_run0 0 0 1 5 (152094028948712) false = box17479_6_gram19_left := by decide +kernel

private def box17479_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram19_run0 0 0 1 5 (152094028948712) true).map Grid.toRows)
private def box17479_6_gram19_right : Option (Grid 12) := box17479_6_gram19_rightRows.map Grid.ofRows
private theorem box17479_6_gram19_right_eq : splitChild? row17479Orientation.signs box17479_6_gram19_run0 0 0 1 5 (152094028948712) true = box17479_6_gram19_right := by decide +kernel

private def box17479_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram19_left.bind (run row17479Orientation.signs 6 0x954343219460615242514051))).map Grid.toRows)
private def box17479_6_gram20_run0 : Option (Grid 12) := box17479_6_gram20_run0Rows.map Grid.ofRows
private theorem box17479_6_gram20_run0_eq : (box17479_6_gram19_left.bind (run row17479Orientation.signs 6 0x954343219460615242514051)) = box17479_6_gram20_run0 := by decide +kernel

private theorem box17479_6_gram20_run : box17479_6_gram19_left.bind (run row17479Orientation.signs 6 0x954343219460615242514051) = box17479_6_gram20_run0 :=
  box17479_6_gram20_run0_eq

private def box17479_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram20_run0 0 0 0 5 (139761579424612) false).map Grid.toRows)
private def box17479_6_gram20_left : Option (Grid 12) := box17479_6_gram20_leftRows.map Grid.ofRows
private theorem box17479_6_gram20_left_eq : splitChild? row17479Orientation.signs box17479_6_gram20_run0 0 0 0 5 (139761579424612) false = box17479_6_gram20_left := by decide +kernel

private def box17479_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_6_gram20_run0 0 0 0 5 (139761579424612) true).map Grid.toRows)
private def box17479_6_gram20_right : Option (Grid 12) := box17479_6_gram20_rightRows.map Grid.ofRows
private theorem box17479_6_gram20_right_eq : splitChild? row17479Orientation.signs box17479_6_gram20_run0 0 0 0 5 (139761579424612) true = box17479_6_gram20_right := by decide +kernel

private def box17479_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram20_left.bind (run row17479Orientation.signs 32 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310b28797a58795a39563957095b685926561939853a2437692905286514321956092504250915071206310321097a5639592658065a05360529560615021505310))).map Grid.toRows)
private def box17479_6_gram21_run0 : Option (Grid 12) := box17479_6_gram21_run0Rows.map Grid.ofRows
private theorem box17479_6_gram21_run0_eq : (box17479_6_gram20_left.bind (run row17479Orientation.signs 32 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310b28797a58795a39563957095b685926561939853a2437692905286514321956092504250915071206310321097a5639592658065a05360529560615021505310)) = box17479_6_gram21_run0 := by decide +kernel

private def box17479_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram21_run0.bind (run row17479Orientation.signs 32 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310))).map Grid.toRows)
private def box17479_6_gram21_run32 : Option (Grid 12) := box17479_6_gram21_run32Rows.map Grid.ofRows
private theorem box17479_6_gram21_run32_eq : (box17479_6_gram21_run0.bind (run row17479Orientation.signs 32 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310)) = box17479_6_gram21_run32 := by decide +kernel

private def box17479_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram21_run32.bind (run row17479Orientation.signs 23 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a86561938093879276927592))).map Grid.toRows)
private def box17479_6_gram21_run64 : Option (Grid 12) := box17479_6_gram21_run64Rows.map Grid.ofRows
private theorem box17479_6_gram21_run64_eq : (box17479_6_gram21_run32.bind (run row17479Orientation.signs 23 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a86561938093879276927592)) = box17479_6_gram21_run64 := by decide +kernel

private theorem box17479_6_gram21_run : box17479_6_gram20_left.bind (run row17479Orientation.signs 87 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310b28797a58795a39563957095b685926561939853a2437692905286514321956092504250915071206310321097a5639592658065a05360529560615021505310) = box17479_6_gram21_run64 :=
  run_from_eq row17479Orientation.signs 32 55 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310b28797a58795a39563957095b685926561939853a2437692905286514321956092504250915071206310321097a5639592658065a05360529560615021505310 box17479_6_gram21_run0_eq (run_from_eq row17479Orientation.signs 32 23 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310 box17479_6_gram21_run32_eq (box17479_6_gram21_run64_eq))

def box17479_6_gram21 : Tree 12 := .close 87 0xb67276b1b681b281b27186907690718061809830813080a97198a8b7809797a5a075a865619380938792769275927092905287b1ba61a890a690986095609250a150715097208610631097a5a0957095a07592656193a1437592b67298529052a832b68195609750925086106310b28797a58795a39563957095b685926561939853a2437692905286514321956092504250915071206310321097a5639592658065a05360529560615021505310
private theorem box17479_6_gram21_checked : box17479_6_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box17479_6_gram21_run (by decide +kernel)

private def box17479_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram20_right.bind (run row17479Orientation.signs 19 0x1085809398608610619398539560634080654053954391436352605240314321425021505310))).map Grid.toRows)
private def box17479_6_gram22_run0 : Option (Grid 12) := box17479_6_gram22_run0Rows.map Grid.ofRows
private theorem box17479_6_gram22_run0_eq : (box17479_6_gram20_right.bind (run row17479Orientation.signs 19 0x1085809398608610619398539560634080654053954391436352605240314321425021505310)) = box17479_6_gram22_run0 := by decide +kernel

private theorem box17479_6_gram22_run : box17479_6_gram20_right.bind (run row17479Orientation.signs 19 0x1085809398608610619398539560634080654053954391436352605240314321425021505310) = box17479_6_gram22_run0 :=
  box17479_6_gram22_run0_eq

def box17479_6_gram22 : Tree 12 := .close 19 0x1085809398608610619398539560634080654053954391436352605240314321425021505310
private theorem box17479_6_gram22_checked : box17479_6_gram22.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box17479_6_gram22_run (by decide +kernel)

def box17479_6_gram20 : Tree 12 := .split 6 0x954343219460615242514051 0 5 (139761579424612) box17479_6_gram21 box17479_6_gram22
private theorem box17479_6_gram20_checked : box17479_6_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box17479_6_gram20_run box17479_6_gram20_left_eq box17479_6_gram20_right_eq box17479_6_gram21_checked box17479_6_gram22_checked

private def box17479_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram19_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_6_gram23_run0 : Option (Grid 12) := box17479_6_gram23_run0Rows.map Grid.ofRows
private theorem box17479_6_gram23_run0_eq : (box17479_6_gram19_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_6_gram23_run0 := by decide +kernel

private theorem box17479_6_gram23_run : box17479_6_gram19_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_6_gram23_run0 :=
  box17479_6_gram23_run0_eq

def box17479_6_gram23 : Tree 12 := .close 1 0x2185
private theorem box17479_6_gram23_checked : box17479_6_gram23.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box17479_6_gram23_run (by decide +kernel)

def box17479_6_gram19 : Tree 12 := .split 2 0x60525310 1 5 (152094028948712) box17479_6_gram20 box17479_6_gram23
private theorem box17479_6_gram19_checked : box17479_6_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box17479_6_gram19_run box17479_6_gram19_left_eq box17479_6_gram19_right_eq box17479_6_gram20_checked box17479_6_gram23_checked

private def box17479_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_6_gram18_right.bind (run row17479Orientation.signs 5 0x52969283985395305310))).map Grid.toRows)
private def box17479_6_gram24_run0 : Option (Grid 12) := box17479_6_gram24_run0Rows.map Grid.ofRows
private theorem box17479_6_gram24_run0_eq : (box17479_6_gram18_right.bind (run row17479Orientation.signs 5 0x52969283985395305310)) = box17479_6_gram24_run0 := by decide +kernel

private theorem box17479_6_gram24_run : box17479_6_gram18_right.bind (run row17479Orientation.signs 5 0x52969283985395305310) = box17479_6_gram24_run0 :=
  box17479_6_gram24_run0_eq

def box17479_6_gram24 : Tree 12 := .close 5 0x52969283985395305310
private theorem box17479_6_gram24_checked : box17479_6_gram24.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box17479_6_gram24_run (by decide +kernel)

def box17479_6_gram18 : Tree 12 := .split 0 0x0 0 5 (161863636092298) box17479_6_gram19 box17479_6_gram24
private theorem box17479_6_gram18_checked : box17479_6_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box17479_6_gram18_run box17479_6_gram18_left_eq box17479_6_gram18_right_eq box17479_6_gram19_checked box17479_6_gram24_checked

def box17479_6_gram14 : Tree 12 := .split 6 0x21303210213032102185b581 0 5 (117659522756926) box17479_6_gram15 box17479_6_gram18
theorem box17479_6_gram14_checked : box17479_6_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_6_gram14_run box17479_6_gram14_left_eq box17479_6_gram14_right_eq box17479_6_gram15_checked box17479_6_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
