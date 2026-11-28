module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram60_right.bind (run row27919Orientation.signs 3 0x985385415471))).map Grid.toRows)
private def box27919_5_gram76_run0 : Option (Grid 12) := box27919_5_gram76_run0Rows.map Grid.ofRows
private theorem box27919_5_gram76_run0_eq : (box27919_5_gram60_right.bind (run row27919Orientation.signs 3 0x985385415471)) = box27919_5_gram76_run0 := by decide +kernel

private theorem box27919_5_gram76_run : box27919_5_gram60_right.bind (run row27919Orientation.signs 3 0x985385415471) = box27919_5_gram76_run0 :=
  box27919_5_gram76_run0_eq

private def box27919_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram76_run0 0 0 3 7 (89116408366095) false).map Grid.toRows)
private def box27919_5_gram76_left : Option (Grid 12) := box27919_5_gram76_leftRows.map Grid.ofRows
private theorem box27919_5_gram76_left_eq : splitChild? row27919Orientation.signs box27919_5_gram76_run0 0 0 3 7 (89116408366095) false = box27919_5_gram76_left := by decide +kernel

private def box27919_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram76_run0 0 0 3 7 (89116408366095) true).map Grid.toRows)
private def box27919_5_gram76_right : Option (Grid 12) := box27919_5_gram76_rightRows.map Grid.ofRows
private theorem box27919_5_gram76_right_eq : splitChild? row27919Orientation.signs box27919_5_gram76_run0 0 0 3 7 (89116408366095) true = box27919_5_gram76_right := by decide +kernel

private def box27919_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram76_left.bind (run row27919Orientation.signs 2 0x43755371))).map Grid.toRows)
private def box27919_5_gram77_run0 : Option (Grid 12) := box27919_5_gram77_run0Rows.map Grid.ofRows
private theorem box27919_5_gram77_run0_eq : (box27919_5_gram76_left.bind (run row27919Orientation.signs 2 0x43755371)) = box27919_5_gram77_run0 := by decide +kernel

private theorem box27919_5_gram77_run : box27919_5_gram76_left.bind (run row27919Orientation.signs 2 0x43755371) = box27919_5_gram77_run0 :=
  box27919_5_gram77_run0_eq

private def box27919_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram77_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27919_5_gram77_left : Option (Grid 12) := box27919_5_gram77_leftRows.map Grid.ofRows
private theorem box27919_5_gram77_left_eq : splitChild? row27919Orientation.signs box27919_5_gram77_run0 0 0 1 7 (-77427599344694) false = box27919_5_gram77_left := by decide +kernel

private def box27919_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram77_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27919_5_gram77_right : Option (Grid 12) := box27919_5_gram77_rightRows.map Grid.ofRows
private theorem box27919_5_gram77_right_eq : splitChild? row27919Orientation.signs box27919_5_gram77_run0 0 0 1 7 (-77427599344694) true = box27919_5_gram77_right := by decide +kernel

private def box27919_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram77_left.bind (run row27919Orientation.signs 6 0x984040318073547143717031))).map Grid.toRows)
private def box27919_5_gram78_run0 : Option (Grid 12) := box27919_5_gram78_run0Rows.map Grid.ofRows
private theorem box27919_5_gram78_run0_eq : (box27919_5_gram77_left.bind (run row27919Orientation.signs 6 0x984040318073547143717031)) = box27919_5_gram78_run0 := by decide +kernel

private theorem box27919_5_gram78_run : box27919_5_gram77_left.bind (run row27919Orientation.signs 6 0x984040318073547143717031) = box27919_5_gram78_run0 :=
  box27919_5_gram78_run0_eq

private def box27919_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram78_run0 0 0 3 7 (77427599344693) false).map Grid.toRows)
private def box27919_5_gram78_left : Option (Grid 12) := box27919_5_gram78_leftRows.map Grid.ofRows
private theorem box27919_5_gram78_left_eq : splitChild? row27919Orientation.signs box27919_5_gram78_run0 0 0 3 7 (77427599344693) false = box27919_5_gram78_left := by decide +kernel

private def box27919_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram78_run0 0 0 3 7 (77427599344693) true).map Grid.toRows)
private def box27919_5_gram78_right : Option (Grid 12) := box27919_5_gram78_rightRows.map Grid.ofRows
private theorem box27919_5_gram78_right_eq : splitChild? row27919Orientation.signs box27919_5_gram78_run0 0 0 3 7 (77427599344693) true = box27919_5_gram78_right := by decide +kernel

private def box27919_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram78_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_5_gram79_run0 : Option (Grid 12) := box27919_5_gram79_run0Rows.map Grid.ofRows
private theorem box27919_5_gram79_run0_eq : (box27919_5_gram78_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_5_gram79_run0 := by decide +kernel

private theorem box27919_5_gram79_run : box27919_5_gram78_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_5_gram79_run0 :=
  box27919_5_gram79_run0_eq

private def box27919_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram79_run0 0 0 1 7 (-83272003855395) false).map Grid.toRows)
private def box27919_5_gram79_left : Option (Grid 12) := box27919_5_gram79_leftRows.map Grid.ofRows
private theorem box27919_5_gram79_left_eq : splitChild? row27919Orientation.signs box27919_5_gram79_run0 0 0 1 7 (-83272003855395) false = box27919_5_gram79_left := by decide +kernel

private def box27919_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram79_run0 0 0 1 7 (-83272003855395) true).map Grid.toRows)
private def box27919_5_gram79_right : Option (Grid 12) := box27919_5_gram79_rightRows.map Grid.ofRows
private theorem box27919_5_gram79_right_eq : splitChild? row27919Orientation.signs box27919_5_gram79_run0 0 0 1 7 (-83272003855395) true = box27919_5_gram79_right := by decide +kernel

private def box27919_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram79_left.bind (run row27919Orientation.signs 15 0x52a3a593a352a3955273a54353413270a394a57494535471537143717031))).map Grid.toRows)
private def box27919_5_gram80_run0 : Option (Grid 12) := box27919_5_gram80_run0Rows.map Grid.ofRows
private theorem box27919_5_gram80_run0_eq : (box27919_5_gram79_left.bind (run row27919Orientation.signs 15 0x52a3a593a352a3955273a54353413270a394a57494535471537143717031)) = box27919_5_gram80_run0 := by decide +kernel

private theorem box27919_5_gram80_run : box27919_5_gram79_left.bind (run row27919Orientation.signs 15 0x52a3a593a352a3955273a54353413270a394a57494535471537143717031) = box27919_5_gram80_run0 :=
  box27919_5_gram80_run0_eq

def box27919_5_gram80 : Tree 12 := .close 15 0x52a3a593a352a3955273a54353413270a394a57494535471537143717031
private theorem box27919_5_gram80_checked : box27919_5_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram80_run (by decide +kernel)

private def box27919_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram79_right.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_5_gram81_run0 : Option (Grid 12) := box27919_5_gram81_run0Rows.map Grid.ofRows
private theorem box27919_5_gram81_run0_eq : (box27919_5_gram79_right.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_5_gram81_run0 := by decide +kernel

private theorem box27919_5_gram81_run : box27919_5_gram79_right.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031) = box27919_5_gram81_run0 :=
  box27919_5_gram81_run0_eq

def box27919_5_gram81 : Tree 12 := .close 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_5_gram81_checked : box27919_5_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram81_run (by decide +kernel)

def box27919_5_gram79 : Tree 12 := .split 1 0x9783 1 7 (-83272003855395) box27919_5_gram80 box27919_5_gram81
private theorem box27919_5_gram79_checked : box27919_5_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram79_run box27919_5_gram79_left_eq box27919_5_gram79_right_eq box27919_5_gram80_checked box27919_5_gram81_checked

private def box27919_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram78_right.bind (run row27919Orientation.signs 3 0x327097833271))).map Grid.toRows)
private def box27919_5_gram82_run0 : Option (Grid 12) := box27919_5_gram82_run0Rows.map Grid.ofRows
private theorem box27919_5_gram82_run0_eq : (box27919_5_gram78_right.bind (run row27919Orientation.signs 3 0x327097833271)) = box27919_5_gram82_run0 := by decide +kernel

private theorem box27919_5_gram82_run : box27919_5_gram78_right.bind (run row27919Orientation.signs 3 0x327097833271) = box27919_5_gram82_run0 :=
  box27919_5_gram82_run0_eq

private def box27919_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram82_run0 0 0 3 7 (83272003855394) false).map Grid.toRows)
private def box27919_5_gram82_left : Option (Grid 12) := box27919_5_gram82_leftRows.map Grid.ofRows
private theorem box27919_5_gram82_left_eq : splitChild? row27919Orientation.signs box27919_5_gram82_run0 0 0 3 7 (83272003855394) false = box27919_5_gram82_left := by decide +kernel

private def box27919_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram82_run0 0 0 3 7 (83272003855394) true).map Grid.toRows)
private def box27919_5_gram82_right : Option (Grid 12) := box27919_5_gram82_rightRows.map Grid.ofRows
private theorem box27919_5_gram82_right_eq : splitChild? row27919Orientation.signs box27919_5_gram82_run0 0 0 3 7 (83272003855394) true = box27919_5_gram82_right := by decide +kernel

private def box27919_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram82_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a274a593a352a791a574a174a791a1749253a791a19452739173975394535341428032709783987382738073975343717031))).map Grid.toRows)
private def box27919_5_gram83_run0 : Option (Grid 12) := box27919_5_gram83_run0Rows.map Grid.ofRows
private theorem box27919_5_gram83_run0_eq : (box27919_5_gram82_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a274a593a352a791a574a174a791a1749253a791a19452739173975394535341428032709783987382738073975343717031)) = box27919_5_gram83_run0 := by decide +kernel

private theorem box27919_5_gram83_run : box27919_5_gram82_left.bind (run row27919Orientation.signs 31 0xa354a593a352a395a295a574a274a593a352a791a574a174a791a1749253a791a19452739173975394535341428032709783987382738073975343717031) = box27919_5_gram83_run0 :=
  box27919_5_gram83_run0_eq

def box27919_5_gram83 : Tree 12 := .close 31 0xa354a593a352a395a295a574a274a593a352a791a574a174a791a1749253a791a19452739173975394535341428032709783987382738073975343717031
private theorem box27919_5_gram83_checked : box27919_5_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram83_run (by decide +kernel)

private def box27919_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram82_right.bind (run row27919Orientation.signs 32 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683b78194802180632063b8b3985097b785608485739273827352739173907392538471827153414031428032709783987382738173807397535371437132717031))).map Grid.toRows)
private def box27919_5_gram84_run0 : Option (Grid 12) := box27919_5_gram84_run0Rows.map Grid.ofRows
private theorem box27919_5_gram84_run0_eq : (box27919_5_gram82_right.bind (run row27919Orientation.signs 32 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683b78194802180632063b8b3985097b785608485739273827352739173907392538471827153414031428032709783987382738173807397535371437132717031)) = box27919_5_gram84_run0 := by decide +kernel

private def box27919_5_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram84_run0.bind (run row27919Orientation.signs 32 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683))).map Grid.toRows)
private def box27919_5_gram84_run32 : Option (Grid 12) := box27919_5_gram84_run32Rows.map Grid.ofRows
private theorem box27919_5_gram84_run32_eq : (box27919_5_gram84_run0.bind (run row27919Orientation.signs 32 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683)) = box27919_5_gram84_run32 := by decide +kernel

private def box27919_5_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram84_run32.bind (run row27919Orientation.signs 6 0x21a992a5a574a174a793a593))).map Grid.toRows)
private def box27919_5_gram84_run64 : Option (Grid 12) := box27919_5_gram84_run64Rows.map Grid.ofRows
private theorem box27919_5_gram84_run64_eq : (box27919_5_gram84_run32.bind (run row27919Orientation.signs 6 0x21a992a5a574a174a793a593)) = box27919_5_gram84_run64 := by decide +kernel

private theorem box27919_5_gram84_run : box27919_5_gram82_right.bind (run row27919Orientation.signs 70 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683b78194802180632063b8b3985097b785608485739273827352739173907392538471827153414031428032709783987382738173807397535371437132717031) = box27919_5_gram84_run64 :=
  run_from_eq row27919Orientation.signs 32 38 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683b78194802180632063b8b3985097b785608485739273827352739173907392538471827153414031428032709783987382738173807397535371437132717031 box27919_5_gram84_run0_eq (run_from_eq row27919Orientation.signs 32 6 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683 box27919_5_gram84_run32_eq (box27919_5_gram84_run64_eq))

def box27919_5_gram84 : Tree 12 := .close 70 0x21a992a5a574a174a793a593a193a352a590a740a540a395a295a095a574a062a791a291a041218092a6a274a1749683a7918271427163b9b397a1749683a791b78163b9b397b175a1949683b78194802180632063b8b3985097b785608485739273827352739173907392538471827153414031428032709783987382738173807397535371437132717031
private theorem box27919_5_gram84_checked : box27919_5_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram84_run (by decide +kernel)

def box27919_5_gram82 : Tree 12 := .split 3 0x327097833271 3 7 (83272003855394) box27919_5_gram83 box27919_5_gram84
private theorem box27919_5_gram82_checked : box27919_5_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram82_run box27919_5_gram82_left_eq box27919_5_gram82_right_eq box27919_5_gram83_checked box27919_5_gram84_checked

def box27919_5_gram78 : Tree 12 := .split 6 0x984040318073547143717031 3 7 (77427599344693) box27919_5_gram79 box27919_5_gram82
private theorem box27919_5_gram78_checked : box27919_5_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram78_run box27919_5_gram78_left_eq box27919_5_gram78_right_eq box27919_5_gram79_checked box27919_5_gram82_checked

private def box27919_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram77_right.bind (run row27919Orientation.signs 9 0x978398719173975353419783817343717031))).map Grid.toRows)
private def box27919_5_gram85_run0 : Option (Grid 12) := box27919_5_gram85_run0Rows.map Grid.ofRows
private theorem box27919_5_gram85_run0_eq : (box27919_5_gram77_right.bind (run row27919Orientation.signs 9 0x978398719173975353419783817343717031)) = box27919_5_gram85_run0 := by decide +kernel

private theorem box27919_5_gram85_run : box27919_5_gram77_right.bind (run row27919Orientation.signs 9 0x978398719173975353419783817343717031) = box27919_5_gram85_run0 :=
  box27919_5_gram85_run0_eq

private def box27919_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram85_run0 0 0 3 7 (77427599344693) false).map Grid.toRows)
private def box27919_5_gram85_left : Option (Grid 12) := box27919_5_gram85_leftRows.map Grid.ofRows
private theorem box27919_5_gram85_left_eq : splitChild? row27919Orientation.signs box27919_5_gram85_run0 0 0 3 7 (77427599344693) false = box27919_5_gram85_left := by decide +kernel

private def box27919_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram85_run0 0 0 3 7 (77427599344693) true).map Grid.toRows)
private def box27919_5_gram85_right : Option (Grid 12) := box27919_5_gram85_rightRows.map Grid.ofRows
private theorem box27919_5_gram85_right_eq : splitChild? row27919Orientation.signs box27919_5_gram85_run0 0 0 3 7 (77427599344693) true = box27919_5_gram85_right := by decide +kernel

private def box27919_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram85_left.bind (run row27919Orientation.signs 2 0x42533270))).map Grid.toRows)
private def box27919_5_gram86_run0 : Option (Grid 12) := box27919_5_gram86_run0Rows.map Grid.ofRows
private theorem box27919_5_gram86_run0_eq : (box27919_5_gram85_left.bind (run row27919Orientation.signs 2 0x42533270)) = box27919_5_gram86_run0 := by decide +kernel

private theorem box27919_5_gram86_run : box27919_5_gram85_left.bind (run row27919Orientation.signs 2 0x42533270) = box27919_5_gram86_run0 :=
  box27919_5_gram86_run0_eq

private def box27919_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram86_run0 0 0 1 7 (-71583194833993) false).map Grid.toRows)
private def box27919_5_gram86_left : Option (Grid 12) := box27919_5_gram86_leftRows.map Grid.ofRows
private theorem box27919_5_gram86_left_eq : splitChild? row27919Orientation.signs box27919_5_gram86_run0 0 0 1 7 (-71583194833993) false = box27919_5_gram86_left := by decide +kernel

private def box27919_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram86_run0 0 0 1 7 (-71583194833993) true).map Grid.toRows)
private def box27919_5_gram86_right : Option (Grid 12) := box27919_5_gram86_rightRows.map Grid.ofRows
private theorem box27919_5_gram86_right_eq : splitChild? row27919Orientation.signs box27919_5_gram86_run0 0 0 1 7 (-71583194833993) true = box27919_5_gram86_right := by decide +kernel

private def box27919_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram86_left.bind (run row27919Orientation.signs 23 0x32a5a395a295a574a793a593a2539253a543a352a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_5_gram87_run0 : Option (Grid 12) := box27919_5_gram87_run0Rows.map Grid.ofRows
private theorem box27919_5_gram87_run0_eq : (box27919_5_gram86_left.bind (run row27919Orientation.signs 23 0x32a5a395a295a574a793a593a2539253a543a352a5745273a79153413270a1949173975394535471537143717031)) = box27919_5_gram87_run0 := by decide +kernel

private theorem box27919_5_gram87_run : box27919_5_gram86_left.bind (run row27919Orientation.signs 23 0x32a5a395a295a574a793a593a2539253a543a352a5745273a79153413270a1949173975394535471537143717031) = box27919_5_gram87_run0 :=
  box27919_5_gram87_run0_eq

def box27919_5_gram87 : Tree 12 := .close 23 0x32a5a395a295a574a793a593a2539253a543a352a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_5_gram87_checked : box27919_5_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram86_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram87_run (by decide +kernel)

private def box27919_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram86_right.bind (run row27919Orientation.signs 22 0x32a5a395a574a274a793a593a352a574a274a7914270a1945273917397539453534140313270547143717031))).map Grid.toRows)
private def box27919_5_gram88_run0 : Option (Grid 12) := box27919_5_gram88_run0Rows.map Grid.ofRows
private theorem box27919_5_gram88_run0_eq : (box27919_5_gram86_right.bind (run row27919Orientation.signs 22 0x32a5a395a574a274a793a593a352a574a274a7914270a1945273917397539453534140313270547143717031)) = box27919_5_gram88_run0 := by decide +kernel

private theorem box27919_5_gram88_run : box27919_5_gram86_right.bind (run row27919Orientation.signs 22 0x32a5a395a574a274a793a593a352a574a274a7914270a1945273917397539453534140313270547143717031) = box27919_5_gram88_run0 :=
  box27919_5_gram88_run0_eq

def box27919_5_gram88 : Tree 12 := .close 22 0x32a5a395a574a274a793a593a352a574a274a7914270a1945273917397539453534140313270547143717031
private theorem box27919_5_gram88_checked : box27919_5_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram86_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram88_run (by decide +kernel)

def box27919_5_gram86 : Tree 12 := .split 2 0x42533270 1 7 (-71583194833993) box27919_5_gram87 box27919_5_gram88
private theorem box27919_5_gram86_checked : box27919_5_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram86_run box27919_5_gram86_left_eq box27919_5_gram86_right_eq box27919_5_gram87_checked box27919_5_gram88_checked

private def box27919_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram85_right.bind (run row27919Orientation.signs 11 0x32709783987381732173425398714371327170313270))).map Grid.toRows)
private def box27919_5_gram89_run0 : Option (Grid 12) := box27919_5_gram89_run0Rows.map Grid.ofRows
private theorem box27919_5_gram89_run0_eq : (box27919_5_gram85_right.bind (run row27919Orientation.signs 11 0x32709783987381732173425398714371327170313270)) = box27919_5_gram89_run0 := by decide +kernel

private theorem box27919_5_gram89_run : box27919_5_gram85_right.bind (run row27919Orientation.signs 11 0x32709783987381732173425398714371327170313270) = box27919_5_gram89_run0 :=
  box27919_5_gram89_run0_eq

private def box27919_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram89_run0 0 0 1 7 (-71583194833993) false).map Grid.toRows)
private def box27919_5_gram89_left : Option (Grid 12) := box27919_5_gram89_leftRows.map Grid.ofRows
private theorem box27919_5_gram89_left_eq : splitChild? row27919Orientation.signs box27919_5_gram89_run0 0 0 1 7 (-71583194833993) false = box27919_5_gram89_left := by decide +kernel

private def box27919_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram89_run0 0 0 1 7 (-71583194833993) true).map Grid.toRows)
private def box27919_5_gram89_right : Option (Grid 12) := box27919_5_gram89_rightRows.map Grid.ofRows
private theorem box27919_5_gram89_right_eq : splitChild? row27919Orientation.signs box27919_5_gram89_run0 0 0 1 7 (-71583194833993) true = box27919_5_gram89_right := by decide +kernel

private def box27919_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram89_left.bind (run row27919Orientation.signs 32 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a274827352739753765365826372a7918571847182714271534121803270b785a19482735273917381738073975376539453637260728571547153714371827132717031))).map Grid.toRows)
private def box27919_5_gram90_run0 : Option (Grid 12) := box27919_5_gram90_run0Rows.map Grid.ofRows
private theorem box27919_5_gram90_run0_eq : (box27919_5_gram89_left.bind (run row27919Orientation.signs 32 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a274827352739753765365826372a7918571847182714271534121803270b785a19482735273917381738073975376539453637260728571547153714371827132717031)) = box27919_5_gram90_run0 := by decide +kernel

private def box27919_5_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram90_run0.bind (run row27919Orientation.signs 32 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a2748273))).map Grid.toRows)
private def box27919_5_gram90_run32 : Option (Grid 12) := box27919_5_gram90_run32Rows.map Grid.ofRows
private theorem box27919_5_gram90_run32_eq : (box27919_5_gram90_run0.bind (run row27919Orientation.signs 32 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a2748273)) = box27919_5_gram90_run32 := by decide +kernel

private def box27919_5_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram90_run32.bind (run row27919Orientation.signs 6 0xa863a862a842863282714271))).map Grid.toRows)
private def box27919_5_gram90_run64 : Option (Grid 12) := box27919_5_gram90_run64Rows.map Grid.ofRows
private theorem box27919_5_gram90_run64_eq : (box27919_5_gram90_run32.bind (run row27919Orientation.signs 6 0xa863a862a842863282714271)) = box27919_5_gram90_run64 := by decide +kernel

private theorem box27919_5_gram90_run : box27919_5_gram89_left.bind (run row27919Orientation.signs 70 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a274827352739753765365826372a7918571847182714271534121803270b785a19482735273917381738073975376539453637260728571547153714371827132717031) = box27919_5_gram90_run64 :=
  run_from_eq row27919Orientation.signs 32 38 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a274827352739753765365826372a7918571847182714271534121803270b785a19482735273917381738073975376539453637260728571547153714371827132717031 box27919_5_gram90_run0_eq (run_from_eq row27919Orientation.signs 32 6 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a2748273 box27919_5_gram90_run32_eq (box27919_5_gram90_run64_eq))

def box27919_5_gram90 : Tree 12 := .close 70 0xa863a862a842863282714271327121306320638732a5a395a295a574a274a764a893a793a5936482a3527632648160816371a593a2539253a54361826372a35261b5b1756184a574a274827352739753765365826372a7918571847182714271534121803270b785a19482735273917381738073975376539453637260728571547153714371827132717031
private theorem box27919_5_gram90_checked : box27919_5_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram90_run (by decide +kernel)

private def box27919_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram89_right.bind (run row27919Orientation.signs 32 0xa274a754a593a753a543a352a395a574a274a793a593a35242712180a574a2745273a79182714271534121803270a1949173817380739753945354715371437182717031))).map Grid.toRows)
private def box27919_5_gram91_run0 : Option (Grid 12) := box27919_5_gram91_run0Rows.map Grid.ofRows
private theorem box27919_5_gram91_run0_eq : (box27919_5_gram89_right.bind (run row27919Orientation.signs 32 0xa274a754a593a753a543a352a395a574a274a793a593a35242712180a574a2745273a79182714271534121803270a1949173817380739753945354715371437182717031)) = box27919_5_gram91_run0 := by decide +kernel

private def box27919_5_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram91_run0.bind (run row27919Orientation.signs 2 0xa274a754))).map Grid.toRows)
private def box27919_5_gram91_run32 : Option (Grid 12) := box27919_5_gram91_run32Rows.map Grid.ofRows
private theorem box27919_5_gram91_run32_eq : (box27919_5_gram91_run0.bind (run row27919Orientation.signs 2 0xa274a754)) = box27919_5_gram91_run32 := by decide +kernel

private theorem box27919_5_gram91_run : box27919_5_gram89_right.bind (run row27919Orientation.signs 34 0xa274a754a593a753a543a352a395a574a274a793a593a35242712180a574a2745273a79182714271534121803270a1949173817380739753945354715371437182717031) = box27919_5_gram91_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0xa274a754a593a753a543a352a395a574a274a793a593a35242712180a574a2745273a79182714271534121803270a1949173817380739753945354715371437182717031 box27919_5_gram91_run0_eq (box27919_5_gram91_run32_eq)

def box27919_5_gram91 : Tree 12 := .close 34 0xa274a754a593a753a543a352a395a574a274a793a593a35242712180a574a2745273a79182714271534121803270a1949173817380739753945354715371437182717031
private theorem box27919_5_gram91_checked : box27919_5_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram91_run (by decide +kernel)

def box27919_5_gram89 : Tree 12 := .split 11 0x32709783987381732173425398714371327170313270 1 7 (-71583194833993) box27919_5_gram90 box27919_5_gram91
private theorem box27919_5_gram89_checked : box27919_5_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram89_run box27919_5_gram89_left_eq box27919_5_gram89_right_eq box27919_5_gram90_checked box27919_5_gram91_checked

def box27919_5_gram85 : Tree 12 := .split 9 0x978398719173975353419783817343717031 3 7 (77427599344693) box27919_5_gram86 box27919_5_gram89
private theorem box27919_5_gram85_checked : box27919_5_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram85_run box27919_5_gram85_left_eq box27919_5_gram85_right_eq box27919_5_gram86_checked box27919_5_gram89_checked

def box27919_5_gram77 : Tree 12 := .split 2 0x43755371 1 7 (-77427599344694) box27919_5_gram78 box27919_5_gram85
private theorem box27919_5_gram77_checked : box27919_5_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram77_run box27919_5_gram77_left_eq box27919_5_gram77_right_eq box27919_5_gram78_checked box27919_5_gram85_checked

private def box27919_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram76_right.bind (run row27919Orientation.signs 7 0x3210978321309875978397533271))).map Grid.toRows)
private def box27919_5_gram92_run0 : Option (Grid 12) := box27919_5_gram92_run0Rows.map Grid.ofRows
private theorem box27919_5_gram92_run0_eq : (box27919_5_gram76_right.bind (run row27919Orientation.signs 7 0x3210978321309875978397533271)) = box27919_5_gram92_run0 := by decide +kernel

private theorem box27919_5_gram92_run : box27919_5_gram76_right.bind (run row27919Orientation.signs 7 0x3210978321309875978397533271) = box27919_5_gram92_run0 :=
  box27919_5_gram92_run0_eq

private def box27919_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram92_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27919_5_gram92_left : Option (Grid 12) := box27919_5_gram92_leftRows.map Grid.ofRows
private theorem box27919_5_gram92_left_eq : splitChild? row27919Orientation.signs box27919_5_gram92_run0 0 0 1 7 (-77427599344694) false = box27919_5_gram92_left := by decide +kernel

private def box27919_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram92_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27919_5_gram92_right : Option (Grid 12) := box27919_5_gram92_rightRows.map Grid.ofRows
private theorem box27919_5_gram92_right_eq : splitChild? row27919Orientation.signs box27919_5_gram92_run0 0 0 1 7 (-77427599344694) true = box27919_5_gram92_right := by decide +kernel

private def box27919_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram92_left.bind (run row27919Orientation.signs 11 0x32102130321043502130321042515021213082713271))).map Grid.toRows)
private def box27919_5_gram93_run0 : Option (Grid 12) := box27919_5_gram93_run0Rows.map Grid.ofRows
private theorem box27919_5_gram93_run0_eq : (box27919_5_gram92_left.bind (run row27919Orientation.signs 11 0x32102130321043502130321042515021213082713271)) = box27919_5_gram93_run0 := by decide +kernel

private theorem box27919_5_gram93_run : box27919_5_gram92_left.bind (run row27919Orientation.signs 11 0x32102130321043502130321042515021213082713271) = box27919_5_gram93_run0 :=
  box27919_5_gram93_run0_eq

private def box27919_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram93_run0 0 0 3 7 (100805217387496) false).map Grid.toRows)
private def box27919_5_gram93_left : Option (Grid 12) := box27919_5_gram93_leftRows.map Grid.ofRows
private theorem box27919_5_gram93_left_eq : splitChild? row27919Orientation.signs box27919_5_gram93_run0 0 0 3 7 (100805217387496) false = box27919_5_gram93_left := by decide +kernel

private def box27919_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram93_run0 0 0 3 7 (100805217387496) true).map Grid.toRows)
private def box27919_5_gram93_right : Option (Grid 12) := box27919_5_gram93_rightRows.map Grid.ofRows
private theorem box27919_5_gram93_right_eq : splitChild? row27919Orientation.signs box27919_5_gram93_run0 0 0 3 7 (100805217387496) true = box27919_5_gram93_right := by decide +kernel

private def box27919_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram93_left.bind (run row27919Orientation.signs 7 0xb397b75397839873817397535371))).map Grid.toRows)
private def box27919_5_gram94_run0 : Option (Grid 12) := box27919_5_gram94_run0Rows.map Grid.ofRows
private theorem box27919_5_gram94_run0_eq : (box27919_5_gram93_left.bind (run row27919Orientation.signs 7 0xb397b75397839873817397535371)) = box27919_5_gram94_run0 := by decide +kernel

private theorem box27919_5_gram94_run : box27919_5_gram93_left.bind (run row27919Orientation.signs 7 0xb397b75397839873817397535371) = box27919_5_gram94_run0 :=
  box27919_5_gram94_run0_eq

private def box27919_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram94_run0 0 0 1 7 (-83272003855395) false).map Grid.toRows)
private def box27919_5_gram94_left : Option (Grid 12) := box27919_5_gram94_leftRows.map Grid.ofRows
private theorem box27919_5_gram94_left_eq : splitChild? row27919Orientation.signs box27919_5_gram94_run0 0 0 1 7 (-83272003855395) false = box27919_5_gram94_left := by decide +kernel

private def box27919_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram94_run0 0 0 1 7 (-83272003855395) true).map Grid.toRows)
private def box27919_5_gram94_right : Option (Grid 12) := box27919_5_gram94_rightRows.map Grid.ofRows
private theorem box27919_5_gram94_right_eq : splitChild? row27919Orientation.signs box27919_5_gram94_run0 0 0 1 7 (-83272003855395) true = box27919_5_gram94_right := by decide +kernel

private def box27919_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram94_left.bind (run row27919Orientation.signs 27 0x21b661736182b28121306320321061b5b1756084b753658240312130b397b785827381738073b7538571847143718271527132717031))).map Grid.toRows)
private def box27919_5_gram95_run0 : Option (Grid 12) := box27919_5_gram95_run0Rows.map Grid.ofRows
private theorem box27919_5_gram95_run0_eq : (box27919_5_gram94_left.bind (run row27919Orientation.signs 27 0x21b661736182b28121306320321061b5b1756084b753658240312130b397b785827381738073b7538571847143718271527132717031)) = box27919_5_gram95_run0 := by decide +kernel

private theorem box27919_5_gram95_run : box27919_5_gram94_left.bind (run row27919Orientation.signs 27 0x21b661736182b28121306320321061b5b1756084b753658240312130b397b785827381738073b7538571847143718271527132717031) = box27919_5_gram95_run0 :=
  box27919_5_gram95_run0_eq

def box27919_5_gram95 : Tree 12 := .close 27 0x21b661736182b28121306320321061b5b1756084b753658240312130b397b785827381738073b7538571847143718271527132717031
private theorem box27919_5_gram95_checked : box27919_5_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram94_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram95_run (by decide +kernel)

private def box27919_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram94_right.bind (run row27919Orientation.signs 32 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791637142716431a186618282719480648021806320a8b961b5b17561846084917397539253658285718471827152714031b7858573817380735471537143717031))).map Grid.toRows)
private def box27919_5_gram96_run0 : Option (Grid 12) := box27919_5_gram96_run0Rows.map Grid.ofRows
private theorem box27919_5_gram96_run0_eq : (box27919_5_gram94_right.bind (run row27919Orientation.signs 32 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791637142716431a186618282719480648021806320a8b961b5b17561846084917397539253658285718471827152714031b7858573817380735471537143717031)) = box27919_5_gram96_run0 := by decide +kernel

private def box27919_5_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram96_run0.bind (run row27919Orientation.signs 16 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791))).map Grid.toRows)
private def box27919_5_gram96_run32 : Option (Grid 12) := box27919_5_gram96_run32Rows.map Grid.ofRows
private theorem box27919_5_gram96_run32_eq : (box27919_5_gram96_run0.bind (run row27919Orientation.signs 16 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791)) = box27919_5_gram96_run32 := by decide +kernel

private theorem box27919_5_gram96_run : box27919_5_gram94_right.bind (run row27919Orientation.signs 48 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791637142716431a186618282719480648021806320a8b961b5b17561846084917397539253658285718471827152714031b7858573817380735471537143717031) = box27919_5_gram96_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791637142716431a186618282719480648021806320a8b961b5b17561846084917397539253658285718471827152714031b7858573817380735471537143717031 box27919_5_gram96_run0_eq (box27919_5_gram96_run32_eq)

def box27919_5_gram96 : Tree 12 := .close 48 0x42a9429794a692a6a29692a5a29596a4a574a764a2649673927364827632a791637142716431a186618282719480648021806320a8b961b5b17561846084917397539253658285718471827152714031b7858573817380735471537143717031
private theorem box27919_5_gram96_checked : box27919_5_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram94_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram96_run (by decide +kernel)

def box27919_5_gram94 : Tree 12 := .split 7 0xb397b75397839873817397535371 1 7 (-83272003855395) box27919_5_gram95 box27919_5_gram96
private theorem box27919_5_gram94_checked : box27919_5_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram93_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram94_run box27919_5_gram94_left_eq box27919_5_gram94_right_eq box27919_5_gram95_checked box27919_5_gram96_checked

private def box27919_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram93_right.bind (run row27919Orientation.signs 15 0x21b6b175b753b25361826152813252712130b397978398738273b7533271))).map Grid.toRows)
private def box27919_5_gram97_run0 : Option (Grid 12) := box27919_5_gram97_run0Rows.map Grid.ofRows
private theorem box27919_5_gram97_run0_eq : (box27919_5_gram93_right.bind (run row27919Orientation.signs 15 0x21b6b175b753b25361826152813252712130b397978398738273b7533271)) = box27919_5_gram97_run0 := by decide +kernel

private theorem box27919_5_gram97_run : box27919_5_gram93_right.bind (run row27919Orientation.signs 15 0x21b6b175b753b25361826152813252712130b397978398738273b7533271) = box27919_5_gram97_run0 :=
  box27919_5_gram97_run0_eq

def box27919_5_gram97 : Tree 12 := .close 15 0x21b6b175b753b25361826152813252712130b397978398738273b7533271
private theorem box27919_5_gram97_checked : box27919_5_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram93_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram97_run (by decide +kernel)

def box27919_5_gram93 : Tree 12 := .split 11 0x32102130321043502130321042515021213082713271 3 7 (100805217387496) box27919_5_gram94 box27919_5_gram97
private theorem box27919_5_gram93_checked : box27919_5_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram92_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram93_run box27919_5_gram93_left_eq box27919_5_gram93_right_eq box27919_5_gram94_checked box27919_5_gram97_checked

private theorem box27919_5_gram98_run : box27919_5_gram92_right.bind (run row27919Orientation.signs 0 0x0) = box27919_5_gram92_right :=
  run_from_zero row27919Orientation.signs 0 box27919_5_gram92_right

private def box27919_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram92_right 0 0 3 7 (100805217387496) false).map Grid.toRows)
private def box27919_5_gram98_left : Option (Grid 12) := box27919_5_gram98_leftRows.map Grid.ofRows
private theorem box27919_5_gram98_left_eq : splitChild? row27919Orientation.signs box27919_5_gram92_right 0 0 3 7 (100805217387496) false = box27919_5_gram98_left := by decide +kernel

private def box27919_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram92_right 0 0 3 7 (100805217387496) true).map Grid.toRows)
private def box27919_5_gram98_right : Option (Grid 12) := box27919_5_gram98_rightRows.map Grid.ofRows
private theorem box27919_5_gram98_right_eq : splitChild? row27919Orientation.signs box27919_5_gram92_right 0 0 3 7 (100805217387496) true = box27919_5_gram98_right := by decide +kernel

private def box27919_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram98_left.bind (run row27919Orientation.signs 19 0xb7532180b397b753827121808271218082712180827197839873827381738073975353717031))).map Grid.toRows)
private def box27919_5_gram99_run0 : Option (Grid 12) := box27919_5_gram99_run0Rows.map Grid.ofRows
private theorem box27919_5_gram99_run0_eq : (box27919_5_gram98_left.bind (run row27919Orientation.signs 19 0xb7532180b397b753827121808271218082712180827197839873827381738073975353717031)) = box27919_5_gram99_run0 := by decide +kernel

private theorem box27919_5_gram99_run : box27919_5_gram98_left.bind (run row27919Orientation.signs 19 0xb7532180b397b753827121808271218082712180827197839873827381738073975353717031) = box27919_5_gram99_run0 :=
  box27919_5_gram99_run0_eq

private def box27919_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram99_run0 0 0 1 7 (-71583194833993) false).map Grid.toRows)
private def box27919_5_gram99_left : Option (Grid 12) := box27919_5_gram99_leftRows.map Grid.ofRows
private theorem box27919_5_gram99_left_eq : splitChild? row27919Orientation.signs box27919_5_gram99_run0 0 0 1 7 (-71583194833993) false = box27919_5_gram99_left := by decide +kernel

private def box27919_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram99_run0 0 0 1 7 (-71583194833993) true).map Grid.toRows)
private def box27919_5_gram99_right : Option (Grid 12) := box27919_5_gram99_rightRows.map Grid.ofRows
private theorem box27919_5_gram99_right_eq : splitChild? row27919Orientation.signs box27919_5_gram99_run0 0 0 1 7 (-71583194833993) true = box27919_5_gram99_right := by decide +kernel

private def box27919_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram99_left.bind (run row27919Orientation.signs 19 0x7062768160816180861060816184618261528471827121808173807365828571827152717031))).map Grid.toRows)
private def box27919_5_gram100_run0 : Option (Grid 12) := box27919_5_gram100_run0Rows.map Grid.ofRows
private theorem box27919_5_gram100_run0_eq : (box27919_5_gram99_left.bind (run row27919Orientation.signs 19 0x7062768160816180861060816184618261528471827121808173807365828571827152717031)) = box27919_5_gram100_run0 := by decide +kernel

private theorem box27919_5_gram100_run : box27919_5_gram99_left.bind (run row27919Orientation.signs 19 0x7062768160816180861060816184618261528471827121808173807365828571827152717031) = box27919_5_gram100_run0 :=
  box27919_5_gram100_run0_eq

def box27919_5_gram100 : Tree 12 := .close 19 0x7062768160816180861060816184618261528471827121808173807365828571827152717031
private theorem box27919_5_gram100_checked : box27919_5_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram99_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram100_run (by decide +kernel)

private def box27919_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram99_right.bind (run row27919Orientation.signs 28 0x638263727632327163218210321021b6b285b1756184b7536182637285718471827152712180b397b7856175817380736582857182717031))).map Grid.toRows)
private def box27919_5_gram101_run0 : Option (Grid 12) := box27919_5_gram101_run0Rows.map Grid.ofRows
private theorem box27919_5_gram101_run0_eq : (box27919_5_gram99_right.bind (run row27919Orientation.signs 28 0x638263727632327163218210321021b6b285b1756184b7536182637285718471827152712180b397b7856175817380736582857182717031)) = box27919_5_gram101_run0 := by decide +kernel

private theorem box27919_5_gram101_run : box27919_5_gram99_right.bind (run row27919Orientation.signs 28 0x638263727632327163218210321021b6b285b1756184b7536182637285718471827152712180b397b7856175817380736582857182717031) = box27919_5_gram101_run0 :=
  box27919_5_gram101_run0_eq

def box27919_5_gram101 : Tree 12 := .close 28 0x638263727632327163218210321021b6b285b1756184b7536182637285718471827152712180b397b7856175817380736582857182717031
private theorem box27919_5_gram101_checked : box27919_5_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram99_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram101_run (by decide +kernel)

def box27919_5_gram99 : Tree 12 := .split 19 0xb7532180b397b753827121808271218082712180827197839873827381738073975353717031 1 7 (-71583194833993) box27919_5_gram100 box27919_5_gram101
private theorem box27919_5_gram99_checked : box27919_5_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram98_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram99_run box27919_5_gram99_left_eq box27919_5_gram99_right_eq box27919_5_gram100_checked box27919_5_gram101_checked

private def box27919_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram98_right.bind (run row27919Orientation.signs 32 0x20868673638260826372806276326371602163208273618261523210827365825271213032108273827121303210605285712130817380735043437132717031))).map Grid.toRows)
private def box27919_5_gram102_run0 : Option (Grid 12) := box27919_5_gram102_run0Rows.map Grid.ofRows
private theorem box27919_5_gram102_run0_eq : (box27919_5_gram98_right.bind (run row27919Orientation.signs 32 0x20868673638260826372806276326371602163208273618261523210827365825271213032108273827121303210605285712130817380735043437132717031)) = box27919_5_gram102_run0 := by decide +kernel

private theorem box27919_5_gram102_run : box27919_5_gram98_right.bind (run row27919Orientation.signs 32 0x20868673638260826372806276326371602163208273618261523210827365825271213032108273827121303210605285712130817380735043437132717031) = box27919_5_gram102_run0 :=
  box27919_5_gram102_run0_eq

def box27919_5_gram102 : Tree 12 := .close 32 0x20868673638260826372806276326371602163208273618261523210827365825271213032108273827121303210605285712130817380735043437132717031
private theorem box27919_5_gram102_checked : box27919_5_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram102_run (by decide +kernel)

def box27919_5_gram98 : Tree 12 := .split 0 0x0 3 7 (100805217387496) box27919_5_gram99 box27919_5_gram102
private theorem box27919_5_gram98_checked : box27919_5_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram92_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram98_run box27919_5_gram98_left_eq box27919_5_gram98_right_eq box27919_5_gram99_checked box27919_5_gram102_checked

def box27919_5_gram92 : Tree 12 := .split 7 0x3210978321309875978397533271 1 7 (-77427599344694) box27919_5_gram93 box27919_5_gram98
private theorem box27919_5_gram92_checked : box27919_5_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram92_run box27919_5_gram92_left_eq box27919_5_gram92_right_eq box27919_5_gram93_checked box27919_5_gram98_checked

def box27919_5_gram76 : Tree 12 := .split 3 0x985385415471 3 7 (89116408366095) box27919_5_gram77 box27919_5_gram92
theorem box27919_5_gram76_checked : box27919_5_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram76_run box27919_5_gram76_left_eq box27919_5_gram76_right_eq box27919_5_gram77_checked box27919_5_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
