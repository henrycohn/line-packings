module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds

/-! # Gram checks for row 30343 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30343_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram28_right.bind (run row30343Orientation.signs 8 0x91b4b17474b1819787b461a4b174a174))).map Grid.toRows)
private def box30343_15_gram50_run0 : Option (Grid 12) := box30343_15_gram50_run0Rows.map Grid.ofRows
private theorem box30343_15_gram50_run0_eq : (box30343_15_gram28_right.bind (run row30343Orientation.signs 8 0x91b4b17474b1819787b461a4b174a174)) = box30343_15_gram50_run0 := by decide +kernel

private theorem box30343_15_gram50_run : box30343_15_gram28_right.bind (run row30343Orientation.signs 8 0x91b4b17474b1819787b461a4b174a174) = box30343_15_gram50_run0 :=
  box30343_15_gram50_run0_eq

private def box30343_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram50_run0 0 0 1 7 (-20050877587516) false).map Grid.toRows)
private def box30343_15_gram50_left : Option (Grid 12) := box30343_15_gram50_leftRows.map Grid.ofRows
private theorem box30343_15_gram50_left_eq : splitChild? row30343Orientation.signs box30343_15_gram50_run0 0 0 1 7 (-20050877587516) false = box30343_15_gram50_left := by decide +kernel

private def box30343_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram50_run0 0 0 1 7 (-20050877587516) true).map Grid.toRows)
private def box30343_15_gram50_right : Option (Grid 12) := box30343_15_gram50_rightRows.map Grid.ofRows
private theorem box30343_15_gram50_right_eq : splitChild? row30343Orientation.signs box30343_15_gram50_run0 0 0 1 7 (-20050877587516) true = box30343_15_gram50_right := by decide +kernel

private theorem box30343_15_gram51_run : box30343_15_gram50_left.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram50_left :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram50_left

private def box30343_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram50_left 0 0 4 7 (-51332166040533) false).map Grid.toRows)
private def box30343_15_gram51_left : Option (Grid 12) := box30343_15_gram51_leftRows.map Grid.ofRows
private theorem box30343_15_gram51_left_eq : splitChild? row30343Orientation.signs box30343_15_gram50_left 0 0 4 7 (-51332166040533) false = box30343_15_gram51_left := by decide +kernel

private def box30343_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram50_left 0 0 4 7 (-51332166040533) true).map Grid.toRows)
private def box30343_15_gram51_right : Option (Grid 12) := box30343_15_gram51_rightRows.map Grid.ofRows
private theorem box30343_15_gram51_right_eq : splitChild? row30343Orientation.signs box30343_15_gram50_left 0 0 4 7 (-51332166040533) true = box30343_15_gram51_right := by decide +kernel

private def box30343_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram51_left.bind (run row30343Orientation.signs 32 0x9532957192312130321093b853b731972197b38792a672b5a9b497b487b495b475b49184ba7475b174b154b154719271b2517251213093b83197b38797b487b475b481b471b4b1745471))).map Grid.toRows)
private def box30343_15_gram52_run0 : Option (Grid 12) := box30343_15_gram52_run0Rows.map Grid.ofRows
private theorem box30343_15_gram52_run0_eq : (box30343_15_gram51_left.bind (run row30343Orientation.signs 32 0x9532957192312130321093b853b731972197b38792a672b5a9b497b487b495b475b49184ba7475b174b154b154719271b2517251213093b83197b38797b487b475b481b471b4b1745471)) = box30343_15_gram52_run0 := by decide +kernel

private def box30343_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram52_run0.bind (run row30343Orientation.signs 5 0x95329571923121303210))).map Grid.toRows)
private def box30343_15_gram52_run32 : Option (Grid 12) := box30343_15_gram52_run32Rows.map Grid.ofRows
private theorem box30343_15_gram52_run32_eq : (box30343_15_gram52_run0.bind (run row30343Orientation.signs 5 0x95329571923121303210)) = box30343_15_gram52_run32 := by decide +kernel

private theorem box30343_15_gram52_run : box30343_15_gram51_left.bind (run row30343Orientation.signs 37 0x9532957192312130321093b853b731972197b38792a672b5a9b497b487b495b475b49184ba7475b174b154b154719271b2517251213093b83197b38797b487b475b481b471b4b1745471) = box30343_15_gram52_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x9532957192312130321093b853b731972197b38792a672b5a9b497b487b495b475b49184ba7475b174b154b154719271b2517251213093b83197b38797b487b475b481b471b4b1745471 box30343_15_gram52_run0_eq (box30343_15_gram52_run32_eq)

def box30343_15_gram52 : Tree 12 := .close 37 0x9532957192312130321093b853b731972197b38792a672b5a9b497b487b495b475b49184ba7475b174b154b154719271b2517251213093b83197b38797b487b475b481b471b4b1745471
private theorem box30343_15_gram52_checked : box30343_15_gram52.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram52_run (by decide +kernel)

private def box30343_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram51_right.bind (run row30343Orientation.signs 27 0x70434071704370914251903140312130319775b4918454b1b041a0419041403193b843b8b3973197b38797b487b481b4ba74b174a174))).map Grid.toRows)
private def box30343_15_gram53_run0 : Option (Grid 12) := box30343_15_gram53_run0Rows.map Grid.ofRows
private theorem box30343_15_gram53_run0_eq : (box30343_15_gram51_right.bind (run row30343Orientation.signs 27 0x70434071704370914251903140312130319775b4918454b1b041a0419041403193b843b8b3973197b38797b487b481b4ba74b174a174)) = box30343_15_gram53_run0 := by decide +kernel

private theorem box30343_15_gram53_run : box30343_15_gram51_right.bind (run row30343Orientation.signs 27 0x70434071704370914251903140312130319775b4918454b1b041a0419041403193b843b8b3973197b38797b487b481b4ba74b174a174) = box30343_15_gram53_run0 :=
  box30343_15_gram53_run0_eq

private def box30343_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram53_run0 0 0 1 7 (-31844621623577) false).map Grid.toRows)
private def box30343_15_gram53_left : Option (Grid 12) := box30343_15_gram53_leftRows.map Grid.ofRows
private theorem box30343_15_gram53_left_eq : splitChild? row30343Orientation.signs box30343_15_gram53_run0 0 0 1 7 (-31844621623577) false = box30343_15_gram53_left := by decide +kernel

private def box30343_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram53_run0 0 0 1 7 (-31844621623577) true).map Grid.toRows)
private def box30343_15_gram53_right : Option (Grid 12) := box30343_15_gram53_rightRows.map Grid.ofRows
private theorem box30343_15_gram53_right_eq : splitChild? row30343Orientation.signs box30343_15_gram53_run0 0 0 1 7 (-31844621623577) true = box30343_15_gram53_right := by decide +kernel

private def box30343_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram53_left.bind (run row30343Orientation.signs 32 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b0545471507175b4547175b450435471531053b775b450b45471b05175b45043547175b45471213053b7319775b4a89491845471a9b475b481b4b174a174b043a97154714071))).map Grid.toRows)
private def box30343_15_gram54_run0 : Option (Grid 12) := box30343_15_gram54_run0Rows.map Grid.ofRows
private theorem box30343_15_gram54_run0_eq : (box30343_15_gram53_left.bind (run row30343Orientation.signs 32 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b0545471507175b4547175b450435471531053b775b450b45471b05175b45043547175b45471213053b7319775b4a89491845471a9b475b481b4b174a174b043a97154714071)) = box30343_15_gram54_run0 := by decide +kernel

private def box30343_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram54_run0.bind (run row30343Orientation.signs 32 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b05454715071))).map Grid.toRows)
private def box30343_15_gram54_run32 : Option (Grid 12) := box30343_15_gram54_run32Rows.map Grid.ofRows
private theorem box30343_15_gram54_run32_eq : (box30343_15_gram54_run0.bind (run row30343Orientation.signs 32 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b05454715071)) = box30343_15_gram54_run32 := by decide +kernel

private def box30343_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram54_run32.bind (run row30343Orientation.signs 22 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b054))).map Grid.toRows)
private def box30343_15_gram54_run64 : Option (Grid 12) := box30343_15_gram54_run64Rows.map Grid.ofRows
private theorem box30343_15_gram54_run64_eq : (box30343_15_gram54_run32.bind (run row30343Orientation.signs 22 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b054)) = box30343_15_gram54_run64 := by decide +kernel

private theorem box30343_15_gram54_run : box30343_15_gram53_left.bind (run row30343Orientation.signs 86 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b0545471507175b4547175b450435471531053b775b450b45471b05175b45043547175b45471213053b7319775b4a89491845471a9b475b481b4b174a174b043a97154714071) = box30343_15_gram54_run64 :=
  run_from_eq row30343Orientation.signs 32 54 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b0545471507175b4547175b450435471531053b775b450b45471b05175b45043547175b45471213053b7319775b4a89491845471a9b475b481b4b174a174b043a97154714071 box30343_15_gram54_run0_eq (run_from_eq row30343Orientation.signs 32 22 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b05454715071 box30343_15_gram54_run32_eq (box30343_15_gram54_run64_eq))

private def box30343_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram54_run64 0 0 4 7 (-40604268997068) false).map Grid.toRows)
private def box30343_15_gram54_left : Option (Grid 12) := box30343_15_gram54_leftRows.map Grid.ofRows
private theorem box30343_15_gram54_left_eq : splitChild? row30343Orientation.signs box30343_15_gram54_run64 0 0 4 7 (-40604268997068) false = box30343_15_gram54_left := by decide +kernel

private def box30343_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram54_run64 0 0 4 7 (-40604268997068) true).map Grid.toRows)
private def box30343_15_gram54_right : Option (Grid 12) := box30343_15_gram54_rightRows.map Grid.ofRows
private theorem box30343_15_gram54_right_eq : splitChild? row30343Orientation.signs box30343_15_gram54_run64 0 0 4 7 (-40604268997068) true = box30343_15_gram54_right := by decide +kernel

private def box30343_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram54_left.bind (run row30343Orientation.signs 9 0x907470939062605292715071407172a06520))).map Grid.toRows)
private def box30343_15_gram55_run0 : Option (Grid 12) := box30343_15_gram55_run0Rows.map Grid.ofRows
private theorem box30343_15_gram55_run0_eq : (box30343_15_gram54_left.bind (run row30343Orientation.signs 9 0x907470939062605292715071407172a06520)) = box30343_15_gram55_run0 := by decide +kernel

private theorem box30343_15_gram55_run : box30343_15_gram54_left.bind (run row30343Orientation.signs 9 0x907470939062605292715071407172a06520) = box30343_15_gram55_run0 :=
  box30343_15_gram55_run0_eq

def box30343_15_gram55 : Tree 12 := .close 9 0x907470939062605292715071407172a06520
private theorem box30343_15_gram55_checked : box30343_15_gram55.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram55_run (by decide +kernel)

private def box30343_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram54_right.bind (run row30343Orientation.signs 9 0x907470939062605292715071407172a06520))).map Grid.toRows)
private def box30343_15_gram56_run0 : Option (Grid 12) := box30343_15_gram56_run0Rows.map Grid.ofRows
private theorem box30343_15_gram56_run0_eq : (box30343_15_gram54_right.bind (run row30343Orientation.signs 9 0x907470939062605292715071407172a06520)) = box30343_15_gram56_run0 := by decide +kernel

private theorem box30343_15_gram56_run : box30343_15_gram54_right.bind (run row30343Orientation.signs 9 0x907470939062605292715071407172a06520) = box30343_15_gram56_run0 :=
  box30343_15_gram56_run0_eq

def box30343_15_gram56 : Tree 12 := .close 9 0x907470939062605292715071407172a06520
private theorem box30343_15_gram56_checked : box30343_15_gram56.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram56_run (by decide +kernel)

def box30343_15_gram54 : Tree 12 := .split 86 0x60a8a296a08675b480b4b0547093807390626052a0b1547192715071407172517051652060a875b480b4b0547093807390626052a0b15471507140717051652060a875b4b05470938073906260525471927150717251705160a875b48073a0b15471705175b4b0545471507175b4547175b450435471531053b775b450b45471b05175b45043547175b45471213053b7319775b4a89491845471a9b475b481b4b174a174b043a97154714071 4 7 (-40604268997068) box30343_15_gram55 box30343_15_gram56
private theorem box30343_15_gram54_checked : box30343_15_gram54.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram54_run box30343_15_gram54_left_eq box30343_15_gram54_right_eq box30343_15_gram55_checked box30343_15_gram56_checked

private def box30343_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram53_right.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071b6a861a8a894b25470939052957192714271504172b5a9b495b475b49184b25475b154b1a971547142717251803121303210319775b481b4b174a17454714071))).map Grid.toRows)
private def box30343_15_gram57_run0 : Option (Grid 12) := box30343_15_gram57_run0Rows.map Grid.ofRows
private theorem box30343_15_gram57_run0_eq : (box30343_15_gram53_right.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071b6a861a8a894b25470939052957192714271504172b5a9b495b475b49184b25475b154b1a971547142717251803121303210319775b481b4b174a17454714071)) = box30343_15_gram57_run0 := by decide +kernel

private def box30343_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram57_run0.bind (run row30343Orientation.signs 29 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071))).map Grid.toRows)
private def box30343_15_gram57_run32 : Option (Grid 12) := box30343_15_gram57_run32Rows.map Grid.ofRows
private theorem box30343_15_gram57_run32_eq : (box30343_15_gram57_run0.bind (run row30343Orientation.signs 29 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071)) = box30343_15_gram57_run32 := by decide +kernel

private theorem box30343_15_gram57_run : box30343_15_gram53_right.bind (run row30343Orientation.signs 61 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071b6a861a8a894b25470939052957192714271504172b5a9b495b475b49184b25475b154b1a971547142717251803121303210319775b481b4b174a17454714071) = box30343_15_gram57_run32 :=
  run_from_eq row30343Orientation.signs 32 29 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071b6a861a8a894b25470939052957192714271504172b5a9b495b475b49184b25475b154b1a971547142717251803121303210319775b481b4b174a17454714071 box30343_15_gram57_run0_eq (box30343_15_gram57_run32_eq)

def box30343_15_gram57 : Tree 12 := .close 61 0x9062605260b1b691b091b0719071507161b0652060a8a096709390626052a0b160b1b091b071907150717093b043905292717251504172b54071b6a861a8a894b25470939052957192714271504172b5a9b495b475b49184b25475b154b1a971547142717251803121303210319775b481b4b174a17454714071
private theorem box30343_15_gram57_checked : box30343_15_gram57.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram57_run (by decide +kernel)

def box30343_15_gram53 : Tree 12 := .split 27 0x70434071704370914251903140312130319775b4918454b1b041a0419041403193b843b8b3973197b38797b487b481b4ba74b174a174 1 7 (-31844621623577) box30343_15_gram54 box30343_15_gram57
private theorem box30343_15_gram53_checked : box30343_15_gram53.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram53_run box30343_15_gram53_left_eq box30343_15_gram53_right_eq box30343_15_gram54_checked box30343_15_gram57_checked

def box30343_15_gram51 : Tree 12 := .split 0 0x0 4 7 (-51332166040533) box30343_15_gram52 box30343_15_gram53
private theorem box30343_15_gram51_checked : box30343_15_gram51.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram51_run box30343_15_gram51_left_eq box30343_15_gram51_right_eq box30343_15_gram52_checked box30343_15_gram53_checked

private def box30343_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram50_right.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174b04397b175b174b1b0814081ba71a5715471b25172519041803140312130321093b843b8b3973197b38797b487b475b4a1b481b4b174a174917474b1ba715471))).map Grid.toRows)
private def box30343_15_gram58_run0 : Option (Grid 12) := box30343_15_gram58_run0Rows.map Grid.ofRows
private theorem box30343_15_gram58_run0_eq : (box30343_15_gram50_right.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174b04397b175b174b1b0814081ba71a5715471b25172519041803140312130321093b843b8b3973197b38797b487b475b4a1b481b4b174a174917474b1ba715471)) = box30343_15_gram58_run0 := by decide +kernel

private def box30343_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram58_run0.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174))).map Grid.toRows)
private def box30343_15_gram58_run32 : Option (Grid 12) := box30343_15_gram58_run32Rows.map Grid.ofRows
private theorem box30343_15_gram58_run32_eq : (box30343_15_gram58_run0.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174)) = box30343_15_gram58_run32 := by decide +kernel

private def box30343_15_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram58_run32.bind (run row30343Orientation.signs 19 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b4))).map Grid.toRows)
private def box30343_15_gram58_run64 : Option (Grid 12) := box30343_15_gram58_run64Rows.map Grid.ofRows
private theorem box30343_15_gram58_run64_eq : (box30343_15_gram58_run32.bind (run row30343Orientation.signs 19 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b4)) = box30343_15_gram58_run64 := by decide +kernel

private theorem box30343_15_gram58_run : box30343_15_gram50_right.bind (run row30343Orientation.signs 83 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174b04397b175b174b1b0814081ba71a5715471b25172519041803140312130321093b843b8b3973197b38797b487b475b4a1b481b4b174a174917474b1ba715471) = box30343_15_gram58_run64 :=
  run_from_eq row30343Orientation.signs 32 51 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174b04397b175b174b1b0814081ba71a5715471b25172519041803140312130321093b843b8b3973197b38797b487b475b4a1b481b4b174a174917474b1ba715471 box30343_15_gram58_run0_eq (run_from_eq row30343Orientation.signs 32 19 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174 box30343_15_gram58_run32_eq (box30343_15_gram58_run64_eq))

def box30343_15_gram58 : Tree 12 := .close 83 0x9062605260b1b691b091b0719071507161a8a89450747093906254b160b19271b07172b5a9b47093906297b160b140b1b6919271b2517251b051a94190312130321093b865a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b49184ba74b174b04397b175b174b1b0814081ba71a5715471b25172519041803140312130321093b843b8b3973197b38797b487b475b4a1b481b4b174a174917474b1ba715471
private theorem box30343_15_gram58_checked : box30343_15_gram58.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram58_run (by decide +kernel)

def box30343_15_gram50 : Tree 12 := .split 8 0x91b4b17474b1819787b461a4b174a174 1 7 (-20050877587516) box30343_15_gram51 box30343_15_gram58
theorem box30343_15_gram50_checked : box30343_15_gram50.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram50_run box30343_15_gram50_left_eq box30343_15_gram50_right_eq box30343_15_gram51_checked box30343_15_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
