module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram237_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_7_gram238_run0 : Option (Grid 12) := box27686_7_gram238_run0Rows.map Grid.ofRows
private theorem box27686_7_gram238_run0_eq : (box27686_7_gram237_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_7_gram238_run0 := by decide +kernel

private theorem box27686_7_gram238_run : box27686_7_gram237_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_7_gram238_run0 :=
  box27686_7_gram238_run0_eq

private def box27686_7_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram238_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram238_left : Option (Grid 12) := box27686_7_gram238_leftRows.map Grid.ofRows
private theorem box27686_7_gram238_left_eq : splitChild? row27686Orientation.signs box27686_7_gram238_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram238_left := by decide +kernel

private def box27686_7_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram238_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram238_right : Option (Grid 12) := box27686_7_gram238_rightRows.map Grid.ofRows
private theorem box27686_7_gram238_right_eq : splitChild? row27686Orientation.signs box27686_7_gram238_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram238_right := by decide +kernel

private def box27686_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram238_left.bind (run row27686Orientation.signs 10 0x9230917397409140974140319143437173417031))).map Grid.toRows)
private def box27686_7_gram239_run0 : Option (Grid 12) := box27686_7_gram239_run0Rows.map Grid.ofRows
private theorem box27686_7_gram239_run0_eq : (box27686_7_gram238_left.bind (run row27686Orientation.signs 10 0x9230917397409140974140319143437173417031)) = box27686_7_gram239_run0 := by decide +kernel

private theorem box27686_7_gram239_run : box27686_7_gram238_left.bind (run row27686Orientation.signs 10 0x9230917397409140974140319143437173417031) = box27686_7_gram239_run0 :=
  box27686_7_gram239_run0_eq

private def box27686_7_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram239_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram239_left : Option (Grid 12) := box27686_7_gram239_leftRows.map Grid.ofRows
private theorem box27686_7_gram239_left_eq : splitChild? row27686Orientation.signs box27686_7_gram239_run0 0 0 1 10 (134803401766387) false = box27686_7_gram239_left := by decide +kernel

private def box27686_7_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram239_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram239_right : Option (Grid 12) := box27686_7_gram239_rightRows.map Grid.ofRows
private theorem box27686_7_gram239_right_eq : splitChild? row27686Orientation.signs box27686_7_gram239_run0 0 0 1 10 (134803401766387) true = box27686_7_gram239_right := by decide +kernel

private def box27686_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram239_left.bind (run row27686Orientation.signs 6 0x987187a3a341a041a471a371))).map Grid.toRows)
private def box27686_7_gram240_run0 : Option (Grid 12) := box27686_7_gram240_run0Rows.map Grid.ofRows
private theorem box27686_7_gram240_run0_eq : (box27686_7_gram239_left.bind (run row27686Orientation.signs 6 0x987187a3a341a041a471a371)) = box27686_7_gram240_run0 := by decide +kernel

private theorem box27686_7_gram240_run : box27686_7_gram239_left.bind (run row27686Orientation.signs 6 0x987187a3a341a041a471a371) = box27686_7_gram240_run0 :=
  box27686_7_gram240_run0_eq

private def box27686_7_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram240_run0 0 0 3 7 (-23801646347297) false).map Grid.toRows)
private def box27686_7_gram240_left : Option (Grid 12) := box27686_7_gram240_leftRows.map Grid.ofRows
private theorem box27686_7_gram240_left_eq : splitChild? row27686Orientation.signs box27686_7_gram240_run0 0 0 3 7 (-23801646347297) false = box27686_7_gram240_left := by decide +kernel

private def box27686_7_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram240_run0 0 0 3 7 (-23801646347297) true).map Grid.toRows)
private def box27686_7_gram240_right : Option (Grid 12) := box27686_7_gram240_rightRows.map Grid.ofRows
private theorem box27686_7_gram240_right_eq : splitChild? row27686Orientation.signs box27686_7_gram240_run0 0 0 3 7 (-23801646347297) true = box27686_7_gram240_right := by decide +kernel

private theorem box27686_7_gram241_run : box27686_7_gram240_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram240_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram240_left

private def box27686_7_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram240_left 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram241_left : Option (Grid 12) := box27686_7_gram241_leftRows.map Grid.ofRows
private theorem box27686_7_gram241_left_eq : splitChild? row27686Orientation.signs box27686_7_gram240_left 0 0 1 7 (-99572289266461) false = box27686_7_gram241_left := by decide +kernel

private def box27686_7_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram240_left 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram241_right : Option (Grid 12) := box27686_7_gram241_rightRows.map Grid.ofRows
private theorem box27686_7_gram241_right_eq : splitChild? row27686Orientation.signs box27686_7_gram240_left 0 0 1 7 (-99572289266461) true = box27686_7_gram241_right := by decide +kernel

private def box27686_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram241_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_7_gram242_run0 : Option (Grid 12) := box27686_7_gram242_run0Rows.map Grid.ofRows
private theorem box27686_7_gram242_run0_eq : (box27686_7_gram241_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_7_gram242_run0 := by decide +kernel

private theorem box27686_7_gram242_run : box27686_7_gram241_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_7_gram242_run0 :=
  box27686_7_gram242_run0_eq

def box27686_7_gram242 : Tree 12 := .close 2 0x71434371
private theorem box27686_7_gram242_checked : box27686_7_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram241_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram242_run (by decide +kernel)

private def box27686_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram241_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_7_gram243_run0 : Option (Grid 12) := box27686_7_gram243_run0Rows.map Grid.ofRows
private theorem box27686_7_gram243_run0_eq : (box27686_7_gram241_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_7_gram243_run0 := by decide +kernel

private theorem box27686_7_gram243_run : box27686_7_gram241_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_7_gram243_run0 :=
  box27686_7_gram243_run0_eq

def box27686_7_gram243 : Tree 12 := .close 2 0x71434371
private theorem box27686_7_gram243_checked : box27686_7_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram243_run (by decide +kernel)

def box27686_7_gram241 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram242 box27686_7_gram243
private theorem box27686_7_gram241_checked : box27686_7_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram240_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram241_run box27686_7_gram241_left_eq box27686_7_gram241_right_eq box27686_7_gram242_checked box27686_7_gram243_checked

private def box27686_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram240_right.bind (run row27686Orientation.signs 17 0x98408493984084938091984084939173807398718471974084a787a38793a3717031))).map Grid.toRows)
private def box27686_7_gram244_run0 : Option (Grid 12) := box27686_7_gram244_run0Rows.map Grid.ofRows
private theorem box27686_7_gram244_run0_eq : (box27686_7_gram240_right.bind (run row27686Orientation.signs 17 0x98408493984084938091984084939173807398718471974084a787a38793a3717031)) = box27686_7_gram244_run0 := by decide +kernel

private theorem box27686_7_gram244_run : box27686_7_gram240_right.bind (run row27686Orientation.signs 17 0x98408493984084938091984084939173807398718471974084a787a38793a3717031) = box27686_7_gram244_run0 :=
  box27686_7_gram244_run0_eq

private def box27686_7_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram244_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram244_left : Option (Grid 12) := box27686_7_gram244_leftRows.map Grid.ofRows
private theorem box27686_7_gram244_left_eq : splitChild? row27686Orientation.signs box27686_7_gram244_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram244_left := by decide +kernel

private def box27686_7_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram244_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram244_right : Option (Grid 12) := box27686_7_gram244_rightRows.map Grid.ofRows
private theorem box27686_7_gram244_right_eq : splitChild? row27686Orientation.signs box27686_7_gram244_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram244_right := by decide +kernel

private def box27686_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram244_left.bind (run row27686Orientation.signs 16 0x71437341431040a884a780a4a09487a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_7_gram245_run0 : Option (Grid 12) := box27686_7_gram245_run0Rows.map Grid.ofRows
private theorem box27686_7_gram245_run0_eq : (box27686_7_gram244_left.bind (run row27686Orientation.signs 16 0x71437341431040a884a780a4a09487a380a38493a983a073a471a37143717031)) = box27686_7_gram245_run0 := by decide +kernel

private theorem box27686_7_gram245_run : box27686_7_gram244_left.bind (run row27686Orientation.signs 16 0x71437341431040a884a780a4a09487a380a38493a983a073a471a37143717031) = box27686_7_gram245_run0 :=
  box27686_7_gram245_run0_eq

def box27686_7_gram245 : Tree 12 := .close 16 0x71437341431040a884a780a4a09487a380a38493a983a073a471a37143717031
private theorem box27686_7_gram245_checked : box27686_7_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram244_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram245_run (by decide +kernel)

private def box27686_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram244_right.bind (run row27686Orientation.signs 15 0x87a38793a37173a8a38787939840974087a380a384938471a37143717031))).map Grid.toRows)
private def box27686_7_gram246_run0 : Option (Grid 12) := box27686_7_gram246_run0Rows.map Grid.ofRows
private theorem box27686_7_gram246_run0_eq : (box27686_7_gram244_right.bind (run row27686Orientation.signs 15 0x87a38793a37173a8a38787939840974087a380a384938471a37143717031)) = box27686_7_gram246_run0 := by decide +kernel

private theorem box27686_7_gram246_run : box27686_7_gram244_right.bind (run row27686Orientation.signs 15 0x87a38793a37173a8a38787939840974087a380a384938471a37143717031) = box27686_7_gram246_run0 :=
  box27686_7_gram246_run0_eq

def box27686_7_gram246 : Tree 12 := .close 15 0x87a38793a37173a8a38787939840974087a380a384938471a37143717031
private theorem box27686_7_gram246_checked : box27686_7_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram246_run (by decide +kernel)

def box27686_7_gram244 : Tree 12 := .split 17 0x98408493984084938091984084939173807398718471974084a787a38793a3717031 1 7 (-99572289266461) box27686_7_gram245 box27686_7_gram246
private theorem box27686_7_gram244_checked : box27686_7_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram244_run box27686_7_gram244_left_eq box27686_7_gram244_right_eq box27686_7_gram245_checked box27686_7_gram246_checked

def box27686_7_gram240 : Tree 12 := .split 6 0x987187a3a341a041a471a371 3 7 (-23801646347297) box27686_7_gram241 box27686_7_gram244
private theorem box27686_7_gram240_checked : box27686_7_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram240_run box27686_7_gram240_left_eq box27686_7_gram240_right_eq box27686_7_gram241_checked box27686_7_gram244_checked

private def box27686_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram239_right.bind (run row27686Orientation.signs 4 0x987187a3a471a371))).map Grid.toRows)
private def box27686_7_gram247_run0 : Option (Grid 12) := box27686_7_gram247_run0Rows.map Grid.ofRows
private theorem box27686_7_gram247_run0_eq : (box27686_7_gram239_right.bind (run row27686Orientation.signs 4 0x987187a3a471a371)) = box27686_7_gram247_run0 := by decide +kernel

private theorem box27686_7_gram247_run : box27686_7_gram239_right.bind (run row27686Orientation.signs 4 0x987187a3a471a371) = box27686_7_gram247_run0 :=
  box27686_7_gram247_run0_eq

private def box27686_7_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram247_run0 0 0 3 7 (-23801646347297) false).map Grid.toRows)
private def box27686_7_gram247_left : Option (Grid 12) := box27686_7_gram247_leftRows.map Grid.ofRows
private theorem box27686_7_gram247_left_eq : splitChild? row27686Orientation.signs box27686_7_gram247_run0 0 0 3 7 (-23801646347297) false = box27686_7_gram247_left := by decide +kernel

private def box27686_7_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram247_run0 0 0 3 7 (-23801646347297) true).map Grid.toRows)
private def box27686_7_gram247_right : Option (Grid 12) := box27686_7_gram247_rightRows.map Grid.ofRows
private theorem box27686_7_gram247_right_eq : splitChild? row27686Orientation.signs box27686_7_gram247_run0 0 0 3 7 (-23801646347297) true = box27686_7_gram247_right := by decide +kernel

private def box27686_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram247_left.bind (run row27686Orientation.signs 27 0xb794b78397319140b398879398739731903150319740914021309173217398715371874140313270974087a375a38493a37143717031))).map Grid.toRows)
private def box27686_7_gram248_run0 : Option (Grid 12) := box27686_7_gram248_run0Rows.map Grid.ofRows
private theorem box27686_7_gram248_run0_eq : (box27686_7_gram247_left.bind (run row27686Orientation.signs 27 0xb794b78397319140b398879398739731903150319740914021309173217398715371874140313270974087a375a38493a37143717031)) = box27686_7_gram248_run0 := by decide +kernel

private theorem box27686_7_gram248_run : box27686_7_gram247_left.bind (run row27686Orientation.signs 27 0xb794b78397319140b398879398739731903150319740914021309173217398715371874140313270974087a375a38493a37143717031) = box27686_7_gram248_run0 :=
  box27686_7_gram248_run0_eq

private def box27686_7_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram248_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram248_left : Option (Grid 12) := box27686_7_gram248_leftRows.map Grid.ofRows
private theorem box27686_7_gram248_left_eq : splitChild? row27686Orientation.signs box27686_7_gram248_run0 0 0 1 10 (146547105933030) false = box27686_7_gram248_left := by decide +kernel

private def box27686_7_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram248_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram248_right : Option (Grid 12) := box27686_7_gram248_rightRows.map Grid.ofRows
private theorem box27686_7_gram248_right_eq : splitChild? row27686Orientation.signs box27686_7_gram248_run0 0 0 1 10 (146547105933030) true = box27686_7_gram248_right := by decide +kernel

private theorem box27686_7_gram249_run : box27686_7_gram248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram248_left

private def box27686_7_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram248_left 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram249_left : Option (Grid 12) := box27686_7_gram249_leftRows.map Grid.ofRows
private theorem box27686_7_gram249_left_eq : splitChild? row27686Orientation.signs box27686_7_gram248_left 0 0 1 7 (-99572289266461) false = box27686_7_gram249_left := by decide +kernel

private def box27686_7_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram248_left 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram249_right : Option (Grid 12) := box27686_7_gram249_rightRows.map Grid.ofRows
private theorem box27686_7_gram249_right_eq : splitChild? row27686Orientation.signs box27686_7_gram248_left 0 0 1 7 (-99572289266461) true = box27686_7_gram249_right := by decide +kernel

private def box27686_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram249_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_7_gram250_run0 : Option (Grid 12) := box27686_7_gram250_run0Rows.map Grid.ofRows
private theorem box27686_7_gram250_run0_eq : (box27686_7_gram249_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_7_gram250_run0 := by decide +kernel

private theorem box27686_7_gram250_run : box27686_7_gram249_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_7_gram250_run0 :=
  box27686_7_gram250_run0_eq

def box27686_7_gram250 : Tree 12 := .close 2 0x71434371
private theorem box27686_7_gram250_checked : box27686_7_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram249_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram250_run (by decide +kernel)

private def box27686_7_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram249_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_7_gram251_run0 : Option (Grid 12) := box27686_7_gram251_run0Rows.map Grid.ofRows
private theorem box27686_7_gram251_run0_eq : (box27686_7_gram249_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_7_gram251_run0 := by decide +kernel

private theorem box27686_7_gram251_run : box27686_7_gram249_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_7_gram251_run0 :=
  box27686_7_gram251_run0_eq

def box27686_7_gram251 : Tree 12 := .close 2 0x71434371
private theorem box27686_7_gram251_checked : box27686_7_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram251_run (by decide +kernel)

def box27686_7_gram249 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram250 box27686_7_gram251
private theorem box27686_7_gram249_checked : box27686_7_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram249_run box27686_7_gram249_left_eq box27686_7_gram249_right_eq box27686_7_gram250_checked box27686_7_gram251_checked

private def box27686_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram248_right.bind (run row27686Orientation.signs 32 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b32192a0a9409140a9b8b7a852b6b1a5b2659083b5738091ba81b781b7a8b198b193ba32b39880a39873a051a0415041b26587a3b573a273527375a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram252_run0 : Option (Grid 12) := box27686_7_gram252_run0Rows.map Grid.ofRows
private theorem box27686_7_gram252_run0_eq : (box27686_7_gram248_right.bind (run row27686Orientation.signs 32 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b32192a0a9409140a9b8b7a852b6b1a5b2659083b5738091ba81b781b7a8b198b193ba32b39880a39873a051a0415041b26587a3b573a273527375a154a1a471a371)) = box27686_7_gram252_run0 := by decide +kernel

private def box27686_7_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram252_run0.bind (run row27686Orientation.signs 15 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b321))).map Grid.toRows)
private def box27686_7_gram252_run32 : Option (Grid 12) := box27686_7_gram252_run32Rows.map Grid.ofRows
private theorem box27686_7_gram252_run32_eq : (box27686_7_gram252_run0.bind (run row27686Orientation.signs 15 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b321)) = box27686_7_gram252_run32 := by decide +kernel

private theorem box27686_7_gram252_run : box27686_7_gram248_right.bind (run row27686Orientation.signs 47 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b32192a0a9409140a9b8b7a852b6b1a5b2659083b5738091ba81b781b7a8b198b193ba32b39880a39873a051a0415041b26587a3b573a273527375a154a1a471a371) = box27686_7_gram252_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b32192a0a9409140a9b8b7a852b6b1a5b2659083b5738091ba81b781b7a8b198b193ba32b39880a39873a051a0415041b26587a3b573a273527375a154a1a471a371 box27686_7_gram252_run0_eq (box27686_7_gram252_run32_eq)

def box27686_7_gram252 : Tree 12 := .close 47 0x734143b9b375b793b573b792b321b7a8b1a5b265b573b792ba329731b32192a0a9409140a9b8b7a852b6b1a5b2659083b5738091ba81b781b7a8b198b193ba32b39880a39873a051a0415041b26587a3b573a273527375a154a1a471a371
private theorem box27686_7_gram252_checked : box27686_7_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram252_run (by decide +kernel)

def box27686_7_gram248 : Tree 12 := .split 27 0xb794b78397319140b398879398739731903150319740914021309173217398715371874140313270974087a375a38493a37143717031 1 10 (146547105933030) box27686_7_gram249 box27686_7_gram252
private theorem box27686_7_gram248_checked : box27686_7_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram248_run box27686_7_gram248_left_eq box27686_7_gram248_right_eq box27686_7_gram249_checked box27686_7_gram252_checked

private def box27686_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram247_right.bind (run row27686Orientation.signs 9 0x84939840804184718741974087a384937031))).map Grid.toRows)
private def box27686_7_gram253_run0 : Option (Grid 12) := box27686_7_gram253_run0Rows.map Grid.ofRows
private theorem box27686_7_gram253_run0_eq : (box27686_7_gram247_right.bind (run row27686Orientation.signs 9 0x84939840804184718741974087a384937031)) = box27686_7_gram253_run0 := by decide +kernel

private theorem box27686_7_gram253_run : box27686_7_gram247_right.bind (run row27686Orientation.signs 9 0x84939840804184718741974087a384937031) = box27686_7_gram253_run0 :=
  box27686_7_gram253_run0_eq

private def box27686_7_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram253_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram253_left : Option (Grid 12) := box27686_7_gram253_leftRows.map Grid.ofRows
private theorem box27686_7_gram253_left_eq : splitChild? row27686Orientation.signs box27686_7_gram253_run0 0 0 1 10 (146547105933030) false = box27686_7_gram253_left := by decide +kernel

private def box27686_7_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram253_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram253_right : Option (Grid 12) := box27686_7_gram253_rightRows.map Grid.ofRows
private theorem box27686_7_gram253_right_eq : splitChild? row27686Orientation.signs box27686_7_gram253_run0 0 0 1 10 (146547105933030) true = box27686_7_gram253_right := by decide +kernel

private def box27686_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram253_left.bind (run row27686Orientation.signs 10 0xb783b39887939873984087a380a3a341a041a471))).map Grid.toRows)
private def box27686_7_gram254_run0 : Option (Grid 12) := box27686_7_gram254_run0Rows.map Grid.ofRows
private theorem box27686_7_gram254_run0_eq : (box27686_7_gram253_left.bind (run row27686Orientation.signs 10 0xb783b39887939873984087a380a3a341a041a471)) = box27686_7_gram254_run0 := by decide +kernel

private theorem box27686_7_gram254_run : box27686_7_gram253_left.bind (run row27686Orientation.signs 10 0xb783b39887939873984087a380a3a341a041a471) = box27686_7_gram254_run0 :=
  box27686_7_gram254_run0_eq

private def box27686_7_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram254_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram254_left : Option (Grid 12) := box27686_7_gram254_leftRows.map Grid.ofRows
private theorem box27686_7_gram254_left_eq : splitChild? row27686Orientation.signs box27686_7_gram254_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram254_left := by decide +kernel

private def box27686_7_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram254_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram254_right : Option (Grid 12) := box27686_7_gram254_rightRows.map Grid.ofRows
private theorem box27686_7_gram254_right_eq : splitChild? row27686Orientation.signs box27686_7_gram254_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram254_right := by decide +kernel

private def box27686_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram254_left.bind (run row27686Orientation.signs 14 0xa094a08480a3a983a341a041a490a9408493a983a073a471a3714371))).map Grid.toRows)
private def box27686_7_gram255_run0 : Option (Grid 12) := box27686_7_gram255_run0Rows.map Grid.ofRows
private theorem box27686_7_gram255_run0_eq : (box27686_7_gram254_left.bind (run row27686Orientation.signs 14 0xa094a08480a3a983a341a041a490a9408493a983a073a471a3714371)) = box27686_7_gram255_run0 := by decide +kernel

private theorem box27686_7_gram255_run : box27686_7_gram254_left.bind (run row27686Orientation.signs 14 0xa094a08480a3a983a341a041a490a9408493a983a073a471a3714371) = box27686_7_gram255_run0 :=
  box27686_7_gram255_run0_eq

def box27686_7_gram255 : Tree 12 := .close 14 0xa094a08480a3a983a341a041a490a9408493a983a073a471a3714371
private theorem box27686_7_gram255_checked : box27686_7_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram254_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram255_run (by decide +kernel)

private def box27686_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram254_right.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573a2735273b792ba323210b3a9b398b265b79497a375a392a3a9839873b573a273527321735371a3413270a9409740b79487a375a3a9839083a073807375a1a471a37197317031))).map Grid.toRows)
private def box27686_7_gram256_run0 : Option (Grid 12) := box27686_7_gram256_run0Rows.map Grid.ofRows
private theorem box27686_7_gram256_run0_eq : (box27686_7_gram254_right.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573a2735273b792ba323210b3a9b398b265b79497a375a392a3a9839873b573a273527321735371a3413270a9409740b79487a375a3a9839083a073807375a1a471a37197317031)) = box27686_7_gram256_run0 := by decide +kernel

private def box27686_7_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram256_run0.bind (run row27686Orientation.signs 7 0x32b5b265b2a3b573a2735273b792))).map Grid.toRows)
private def box27686_7_gram256_run32 : Option (Grid 12) := box27686_7_gram256_run32Rows.map Grid.ofRows
private theorem box27686_7_gram256_run32_eq : (box27686_7_gram256_run0.bind (run row27686Orientation.signs 7 0x32b5b265b2a3b573a2735273b792)) = box27686_7_gram256_run32 := by decide +kernel

private theorem box27686_7_gram256_run : box27686_7_gram254_right.bind (run row27686Orientation.signs 39 0x32b5b265b2a3b573a2735273b792ba323210b3a9b398b265b79497a375a392a3a9839873b573a273527321735371a3413270a9409740b79487a375a3a9839083a073807375a1a471a37197317031) = box27686_7_gram256_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x32b5b265b2a3b573a2735273b792ba323210b3a9b398b265b79497a375a392a3a9839873b573a273527321735371a3413270a9409740b79487a375a3a9839083a073807375a1a471a37197317031 box27686_7_gram256_run0_eq (box27686_7_gram256_run32_eq)

def box27686_7_gram256 : Tree 12 := .close 39 0x32b5b265b2a3b573a2735273b792ba323210b3a9b398b265b79497a375a392a3a9839873b573a273527321735371a3413270a9409740b79487a375a3a9839083a073807375a1a471a37197317031
private theorem box27686_7_gram256_checked : box27686_7_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram254_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram256_run (by decide +kernel)

def box27686_7_gram254 : Tree 12 := .split 10 0xb783b39887939873984087a380a3a341a041a471 1 7 (-99572289266461) box27686_7_gram255 box27686_7_gram256
private theorem box27686_7_gram254_checked : box27686_7_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram254_run box27686_7_gram254_left_eq box27686_7_gram254_right_eq box27686_7_gram255_checked box27686_7_gram256_checked

private def box27686_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram253_right.bind (run row27686Orientation.signs 9 0xb783b39887939873984087a380a3a341a041))).map Grid.toRows)
private def box27686_7_gram257_run0 : Option (Grid 12) := box27686_7_gram257_run0Rows.map Grid.ofRows
private theorem box27686_7_gram257_run0_eq : (box27686_7_gram253_right.bind (run row27686Orientation.signs 9 0xb783b39887939873984087a380a3a341a041)) = box27686_7_gram257_run0 := by decide +kernel

private theorem box27686_7_gram257_run : box27686_7_gram253_right.bind (run row27686Orientation.signs 9 0xb783b39887939873984087a380a3a341a041) = box27686_7_gram257_run0 :=
  box27686_7_gram257_run0_eq

private def box27686_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram257_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram257_left : Option (Grid 12) := box27686_7_gram257_leftRows.map Grid.ofRows
private theorem box27686_7_gram257_left_eq : splitChild? row27686Orientation.signs box27686_7_gram257_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram257_left := by decide +kernel

private def box27686_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram257_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram257_right : Option (Grid 12) := box27686_7_gram257_rightRows.map Grid.ofRows
private theorem box27686_7_gram257_right_eq : splitChild? row27686Orientation.signs box27686_7_gram257_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram257_right := by decide +kernel

private def box27686_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram257_left.bind (run row27686Orientation.signs 15 0x52b6b2a3b5735273b398b79497839873a2733270974087a375a1a3717031))).map Grid.toRows)
private def box27686_7_gram258_run0 : Option (Grid 12) := box27686_7_gram258_run0Rows.map Grid.ofRows
private theorem box27686_7_gram258_run0_eq : (box27686_7_gram257_left.bind (run row27686Orientation.signs 15 0x52b6b2a3b5735273b398b79497839873a2733270974087a375a1a3717031)) = box27686_7_gram258_run0 := by decide +kernel

private theorem box27686_7_gram258_run : box27686_7_gram257_left.bind (run row27686Orientation.signs 15 0x52b6b2a3b5735273b398b79497839873a2733270974087a375a1a3717031) = box27686_7_gram258_run0 :=
  box27686_7_gram258_run0_eq

def box27686_7_gram258 : Tree 12 := .close 15 0x52b6b2a3b5735273b398b79497839873a2733270974087a375a1a3717031
private theorem box27686_7_gram258_checked : box27686_7_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram258_run (by decide +kernel)

private def box27686_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram257_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b792ba323210b398b26592a39873b573a2735273217353713270a9409740b79487a3a983a07275a1a471a37197317031))).map Grid.toRows)
private def box27686_7_gram259_run0 : Option (Grid 12) := box27686_7_gram259_run0Rows.map Grid.ofRows
private theorem box27686_7_gram259_run0_eq : (box27686_7_gram257_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b792ba323210b398b26592a39873b573a2735273217353713270a9409740b79487a3a983a07275a1a471a37197317031)) = box27686_7_gram259_run0 := by decide +kernel

private theorem box27686_7_gram259_run : box27686_7_gram257_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b792ba323210b398b26592a39873b573a2735273217353713270a9409740b79487a3a983a07275a1a471a37197317031) = box27686_7_gram259_run0 :=
  box27686_7_gram259_run0_eq

def box27686_7_gram259 : Tree 12 := .close 29 0x52b6b2a3b573a2735273b792ba323210b398b26592a39873b573a2735273217353713270a9409740b79487a3a983a07275a1a471a37197317031
private theorem box27686_7_gram259_checked : box27686_7_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram259_run (by decide +kernel)

def box27686_7_gram257 : Tree 12 := .split 9 0xb783b39887939873984087a380a3a341a041 1 7 (-99572289266461) box27686_7_gram258 box27686_7_gram259
private theorem box27686_7_gram257_checked : box27686_7_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram253_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram257_run box27686_7_gram257_left_eq box27686_7_gram257_right_eq box27686_7_gram258_checked box27686_7_gram259_checked

def box27686_7_gram253 : Tree 12 := .split 9 0x84939840804184718741974087a384937031 1 10 (146547105933030) box27686_7_gram254 box27686_7_gram257
private theorem box27686_7_gram253_checked : box27686_7_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram253_run box27686_7_gram253_left_eq box27686_7_gram253_right_eq box27686_7_gram254_checked box27686_7_gram257_checked

def box27686_7_gram247 : Tree 12 := .split 4 0x987187a3a471a371 3 7 (-23801646347297) box27686_7_gram248 box27686_7_gram253
private theorem box27686_7_gram247_checked : box27686_7_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram247_run box27686_7_gram247_left_eq box27686_7_gram247_right_eq box27686_7_gram248_checked box27686_7_gram253_checked

def box27686_7_gram239 : Tree 12 := .split 10 0x9230917397409140974140319143437173417031 1 10 (134803401766387) box27686_7_gram240 box27686_7_gram247
private theorem box27686_7_gram239_checked : box27686_7_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram239_run box27686_7_gram239_left_eq box27686_7_gram239_right_eq box27686_7_gram240_checked box27686_7_gram247_checked

private def box27686_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram238_right.bind (run row27686Orientation.signs 14 0x217332102173503121305371a941954140313270914375a143717031))).map Grid.toRows)
private def box27686_7_gram260_run0 : Option (Grid 12) := box27686_7_gram260_run0Rows.map Grid.ofRows
private theorem box27686_7_gram260_run0_eq : (box27686_7_gram238_right.bind (run row27686Orientation.signs 14 0x217332102173503121305371a941954140313270914375a143717031)) = box27686_7_gram260_run0 := by decide +kernel

private theorem box27686_7_gram260_run : box27686_7_gram238_right.bind (run row27686Orientation.signs 14 0x217332102173503121305371a941954140313270914375a143717031) = box27686_7_gram260_run0 :=
  box27686_7_gram260_run0_eq

private def box27686_7_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram260_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram260_left : Option (Grid 12) := box27686_7_gram260_leftRows.map Grid.ofRows
private theorem box27686_7_gram260_left_eq : splitChild? row27686Orientation.signs box27686_7_gram260_run0 0 0 1 10 (134803401766387) false = box27686_7_gram260_left := by decide +kernel

private def box27686_7_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram260_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram260_right : Option (Grid 12) := box27686_7_gram260_rightRows.map Grid.ofRows
private theorem box27686_7_gram260_right_eq : splitChild? row27686Orientation.signs box27686_7_gram260_run0 0 0 1 10 (134803401766387) true = box27686_7_gram260_right := by decide +kernel

private def box27686_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram260_left.bind (run row27686Orientation.signs 11 0x2130632032102173605250413210527375a121303210))).map Grid.toRows)
private def box27686_7_gram261_run0 : Option (Grid 12) := box27686_7_gram261_run0Rows.map Grid.ofRows
private theorem box27686_7_gram261_run0_eq : (box27686_7_gram260_left.bind (run row27686Orientation.signs 11 0x2130632032102173605250413210527375a121303210)) = box27686_7_gram261_run0 := by decide +kernel

private theorem box27686_7_gram261_run : box27686_7_gram260_left.bind (run row27686Orientation.signs 11 0x2130632032102173605250413210527375a121303210) = box27686_7_gram261_run0 :=
  box27686_7_gram261_run0_eq

private def box27686_7_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram261_run0 0 0 3 7 (-23929224488543) false).map Grid.toRows)
private def box27686_7_gram261_left : Option (Grid 12) := box27686_7_gram261_leftRows.map Grid.ofRows
private theorem box27686_7_gram261_left_eq : splitChild? row27686Orientation.signs box27686_7_gram261_run0 0 0 3 7 (-23929224488543) false = box27686_7_gram261_left := by decide +kernel

private def box27686_7_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram261_run0 0 0 3 7 (-23929224488543) true).map Grid.toRows)
private def box27686_7_gram261_right : Option (Grid 12) := box27686_7_gram261_rightRows.map Grid.ofRows
private theorem box27686_7_gram261_right_eq : splitChild? row27686Orientation.signs box27686_7_gram261_run0 0 0 3 7 (-23929224488543) true = box27686_7_gram261_right := by decide +kernel

private def box27686_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram261_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_7_gram262_run0 : Option (Grid 12) := box27686_7_gram262_run0Rows.map Grid.ofRows
private theorem box27686_7_gram262_run0_eq : (box27686_7_gram261_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_7_gram262_run0 := by decide +kernel

private theorem box27686_7_gram262_run : box27686_7_gram261_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_7_gram262_run0 :=
  box27686_7_gram262_run0_eq

def box27686_7_gram262 : Tree 12 := .close 2 0x31744371
private theorem box27686_7_gram262_checked : box27686_7_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram262_run (by decide +kernel)

private def box27686_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram261_right.bind (run row27686Orientation.signs 26 0x61a5a621213061a5a2732173a6213210a273217321303210217363522130321052732173615253712130321075a352732173a371))).map Grid.toRows)
private def box27686_7_gram263_run0 : Option (Grid 12) := box27686_7_gram263_run0Rows.map Grid.ofRows
private theorem box27686_7_gram263_run0_eq : (box27686_7_gram261_right.bind (run row27686Orientation.signs 26 0x61a5a621213061a5a2732173a6213210a273217321303210217363522130321052732173615253712130321075a352732173a371)) = box27686_7_gram263_run0 := by decide +kernel

private theorem box27686_7_gram263_run : box27686_7_gram261_right.bind (run row27686Orientation.signs 26 0x61a5a621213061a5a2732173a6213210a273217321303210217363522130321052732173615253712130321075a352732173a371) = box27686_7_gram263_run0 :=
  box27686_7_gram263_run0_eq

private def box27686_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram263_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram263_left : Option (Grid 12) := box27686_7_gram263_leftRows.map Grid.ofRows
private theorem box27686_7_gram263_left_eq : splitChild? row27686Orientation.signs box27686_7_gram263_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram263_left := by decide +kernel

private def box27686_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram263_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram263_right : Option (Grid 12) := box27686_7_gram263_rightRows.map Grid.ofRows
private theorem box27686_7_gram263_right_eq : splitChild? row27686Orientation.signs box27686_7_gram263_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram263_right := by decide +kernel

private def box27686_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram263_left.bind (run row27686Orientation.signs 32 0x869196819861862191408230961086b996b886a561a5a693a98390839873857382738173807380919871857153719741403163216021a94091409610321061a587a375a3a07391439043a471a37143717031a621602121303210))).map Grid.toRows)
private def box27686_7_gram264_run0 : Option (Grid 12) := box27686_7_gram264_run0Rows.map Grid.ofRows
private theorem box27686_7_gram264_run0_eq : (box27686_7_gram263_left.bind (run row27686Orientation.signs 32 0x869196819861862191408230961086b996b886a561a5a693a98390839873857382738173807380919871857153719741403163216021a94091409610321061a587a375a3a07391439043a471a37143717031a621602121303210)) = box27686_7_gram264_run0 := by decide +kernel

private def box27686_7_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram264_run0.bind (run row27686Orientation.signs 13 0x869196819861862191408230961086b996b886a561a5a693a983))).map Grid.toRows)
private def box27686_7_gram264_run32 : Option (Grid 12) := box27686_7_gram264_run32Rows.map Grid.ofRows
private theorem box27686_7_gram264_run32_eq : (box27686_7_gram264_run0.bind (run row27686Orientation.signs 13 0x869196819861862191408230961086b996b886a561a5a693a983)) = box27686_7_gram264_run32 := by decide +kernel

private theorem box27686_7_gram264_run : box27686_7_gram263_left.bind (run row27686Orientation.signs 45 0x869196819861862191408230961086b996b886a561a5a693a98390839873857382738173807380919871857153719741403163216021a94091409610321061a587a375a3a07391439043a471a37143717031a621602121303210) = box27686_7_gram264_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x869196819861862191408230961086b996b886a561a5a693a98390839873857382738173807380919871857153719741403163216021a94091409610321061a587a375a3a07391439043a471a37143717031a621602121303210 box27686_7_gram264_run0_eq (box27686_7_gram264_run32_eq)

def box27686_7_gram264 : Tree 12 := .close 45 0x869196819861862191408230961086b996b886a561a5a693a98390839873857382738173807380919871857153719741403163216021a94091409610321061a587a375a3a07391439043a471a37143717031a621602121303210
private theorem box27686_7_gram264_checked : box27686_7_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram264_run (by decide +kernel)

private def box27686_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram263_right.bind (run row27686Orientation.signs 32 0x716276327691976197417621632191409610321061a5a693a98321739043637298314031762163216021a94021309610321061a52173a073914376a2607276327032a471a37143717031a621632121303210))).map Grid.toRows)
private def box27686_7_gram265_run0 : Option (Grid 12) := box27686_7_gram265_run0Rows.map Grid.ofRows
private theorem box27686_7_gram265_run0_eq : (box27686_7_gram263_right.bind (run row27686Orientation.signs 32 0x716276327691976197417621632191409610321061a5a693a98321739043637298314031762163216021a94021309610321061a52173a073914376a2607276327032a471a37143717031a621632121303210)) = box27686_7_gram265_run0 := by decide +kernel

private def box27686_7_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram265_run0.bind (run row27686Orientation.signs 9 0x716276327691976197417621632191409610))).map Grid.toRows)
private def box27686_7_gram265_run32 : Option (Grid 12) := box27686_7_gram265_run32Rows.map Grid.ofRows
private theorem box27686_7_gram265_run32_eq : (box27686_7_gram265_run0.bind (run row27686Orientation.signs 9 0x716276327691976197417621632191409610)) = box27686_7_gram265_run32 := by decide +kernel

private theorem box27686_7_gram265_run : box27686_7_gram263_right.bind (run row27686Orientation.signs 41 0x716276327691976197417621632191409610321061a5a693a98321739043637298314031762163216021a94021309610321061a52173a073914376a2607276327032a471a37143717031a621632121303210) = box27686_7_gram265_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x716276327691976197417621632191409610321061a5a693a98321739043637298314031762163216021a94021309610321061a52173a073914376a2607276327032a471a37143717031a621632121303210 box27686_7_gram265_run0_eq (box27686_7_gram265_run32_eq)

def box27686_7_gram265 : Tree 12 := .close 41 0x716276327691976197417621632191409610321061a5a693a98321739043637298314031762163216021a94021309610321061a52173a073914376a2607276327032a471a37143717031a621632121303210
private theorem box27686_7_gram265_checked : box27686_7_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram265_run (by decide +kernel)

def box27686_7_gram263 : Tree 12 := .split 26 0x61a5a621213061a5a2732173a6213210a273217321303210217363522130321052732173615253712130321075a352732173a371 1 7 (-76084880933175) box27686_7_gram264 box27686_7_gram265
private theorem box27686_7_gram263_checked : box27686_7_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram263_run box27686_7_gram263_left_eq box27686_7_gram263_right_eq box27686_7_gram264_checked box27686_7_gram265_checked

def box27686_7_gram261 : Tree 12 := .split 11 0x2130632032102173605250413210527375a121303210 3 7 (-23929224488543) box27686_7_gram262 box27686_7_gram263
private theorem box27686_7_gram261_checked : box27686_7_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram261_run box27686_7_gram261_left_eq box27686_7_gram261_right_eq box27686_7_gram262_checked box27686_7_gram263_checked

private def box27686_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram260_right.bind (run row27686Orientation.signs 6 0x63725371321087a175a1a471))).map Grid.toRows)
private def box27686_7_gram266_run0 : Option (Grid 12) := box27686_7_gram266_run0Rows.map Grid.ofRows
private theorem box27686_7_gram266_run0_eq : (box27686_7_gram260_right.bind (run row27686Orientation.signs 6 0x63725371321087a175a1a471)) = box27686_7_gram266_run0 := by decide +kernel

private theorem box27686_7_gram266_run : box27686_7_gram260_right.bind (run row27686Orientation.signs 6 0x63725371321087a175a1a471) = box27686_7_gram266_run0 :=
  box27686_7_gram266_run0_eq

private def box27686_7_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram266_run0 0 0 3 7 (-23929224488543) false).map Grid.toRows)
private def box27686_7_gram266_left : Option (Grid 12) := box27686_7_gram266_leftRows.map Grid.ofRows
private theorem box27686_7_gram266_left_eq : splitChild? row27686Orientation.signs box27686_7_gram266_run0 0 0 3 7 (-23929224488543) false = box27686_7_gram266_left := by decide +kernel

private def box27686_7_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram266_run0 0 0 3 7 (-23929224488543) true).map Grid.toRows)
private def box27686_7_gram266_right : Option (Grid 12) := box27686_7_gram266_rightRows.map Grid.ofRows
private theorem box27686_7_gram266_right_eq : splitChild? row27686Orientation.signs box27686_7_gram266_run0 0 0 3 7 (-23929224488543) true = box27686_7_gram266_right := by decide +kernel

private def box27686_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram266_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_7_gram267_run0 : Option (Grid 12) := box27686_7_gram267_run0Rows.map Grid.ofRows
private theorem box27686_7_gram267_run0_eq : (box27686_7_gram266_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_7_gram267_run0 := by decide +kernel

private theorem box27686_7_gram267_run : box27686_7_gram266_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_7_gram267_run0 :=
  box27686_7_gram267_run0_eq

def box27686_7_gram267 : Tree 12 := .close 2 0x31744371
private theorem box27686_7_gram267_checked : box27686_7_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram267_run (by decide +kernel)

private def box27686_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram266_right.bind (run row27686Orientation.signs 32 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5a2732173507376a2843270324231a6212130321061a5a27382732173a621321061a52173a62121303210a27321732130321061a585732173213087a375a3a371))).map Grid.toRows)
private def box27686_7_gram268_run0 : Option (Grid 12) := box27686_7_gram268_run0Rows.map Grid.ofRows
private theorem box27686_7_gram268_run0_eq : (box27686_7_gram266_right.bind (run row27686Orientation.signs 32 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5a2732173507376a2843270324231a6212130321061a5a27382732173a621321061a52173a62121303210a27321732130321061a585732173213087a375a3a371)) = box27686_7_gram268_run0 := by decide +kernel

private def box27686_7_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram268_run0.bind (run row27686Orientation.signs 18 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5))).map Grid.toRows)
private def box27686_7_gram268_run32 : Option (Grid 12) := box27686_7_gram268_run32Rows.map Grid.ofRows
private theorem box27686_7_gram268_run32_eq : (box27686_7_gram268_run0.bind (run row27686Orientation.signs 18 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5)) = box27686_7_gram268_run32 := by decide +kernel

private theorem box27686_7_gram268_run : box27686_7_gram266_right.bind (run row27686Orientation.signs 50 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5a2732173507376a2843270324231a6212130321061a5a27382732173a621321061a52173a62121303210a27321732130321061a585732173213087a375a3a371) = box27686_7_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5a2732173507376a2843270324231a6212130321061a5a27382732173a621321061a52173a62121303210a27321732130321061a585732173213087a375a3a371 box27686_7_gram268_run0_eq (box27686_7_gram268_run32_eq)

private def box27686_7_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram268_run32 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram268_left : Option (Grid 12) := box27686_7_gram268_leftRows.map Grid.ofRows
private theorem box27686_7_gram268_left_eq : splitChild? row27686Orientation.signs box27686_7_gram268_run32 0 0 1 7 (-76084880933175) false = box27686_7_gram268_left := by decide +kernel

private def box27686_7_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram268_run32 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram268_right : Option (Grid 12) := box27686_7_gram268_rightRows.map Grid.ofRows
private theorem box27686_7_gram268_right_eq : splitChild? row27686Orientation.signs box27686_7_gram268_run32 0 0 1 7 (-76084880933175) true = box27686_7_gram268_right := by decide +kernel

private def box27686_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram268_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a98398738573974187416321a940984091409610321086b998b687a375a38493a07380739853954391439043a47184715471a3716371537143717031862160219610))).map Grid.toRows)
private def box27686_7_gram269_run0 : Option (Grid 12) := box27686_7_gram269_run0Rows.map Grid.ofRows
private theorem box27686_7_gram269_run0_eq : (box27686_7_gram268_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a98398738573974187416321a940984091409610321086b998b687a375a38493a07380739853954391439043a47184715471a3716371537143717031862160219610)) = box27686_7_gram269_run0 := by decide +kernel

private def box27686_7_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram269_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b686a563a5a693a983))).map Grid.toRows)
private def box27686_7_gram269_run32 : Option (Grid 12) := box27686_7_gram269_run32Rows.map Grid.ofRows
private theorem box27686_7_gram269_run32_eq : (box27686_7_gram269_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b686a563a5a693a983)) = box27686_7_gram269_run32 := by decide +kernel

private theorem box27686_7_gram269_run : box27686_7_gram268_left.bind (run row27686Orientation.signs 39 0x63b8b39898b686a563a5a693a98398738573974187416321a940984091409610321086b998b687a375a38493a07380739853954391439043a47184715471a3716371537143717031862160219610) = box27686_7_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b686a563a5a693a98398738573974187416321a940984091409610321086b998b687a375a38493a07380739853954391439043a47184715471a3716371537143717031862160219610 box27686_7_gram269_run0_eq (box27686_7_gram269_run32_eq)

def box27686_7_gram269 : Tree 12 := .close 39 0x63b8b39898b686a563a5a693a98398738573974187416321a940984091409610321086b998b687a375a38493a07380739853954391439043a47184715471a3716371537143717031862160219610
private theorem box27686_7_gram269_checked : box27686_7_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram269_run (by decide +kernel)

private def box27686_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram268_right.bind (run row27686Orientation.signs 22 0x769197619741762191402130321061a590a3a693a9832173a073914363729671a3716371437197417621a940))).map Grid.toRows)
private def box27686_7_gram270_run0 : Option (Grid 12) := box27686_7_gram270_run0Rows.map Grid.ofRows
private theorem box27686_7_gram270_run0_eq : (box27686_7_gram268_right.bind (run row27686Orientation.signs 22 0x769197619741762191402130321061a590a3a693a9832173a073914363729671a3716371437197417621a940)) = box27686_7_gram270_run0 := by decide +kernel

private theorem box27686_7_gram270_run : box27686_7_gram268_right.bind (run row27686Orientation.signs 22 0x769197619741762191402130321061a590a3a693a9832173a073914363729671a3716371437197417621a940) = box27686_7_gram270_run0 :=
  box27686_7_gram270_run0_eq

def box27686_7_gram270 : Tree 12 := .close 22 0x769197619741762191402130321061a590a3a693a9832173a073914363729671a3716371437197417621a940
private theorem box27686_7_gram270_checked : box27686_7_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram270_run (by decide +kernel)

def box27686_7_gram268 : Tree 12 := .split 50 0x98b661a5a6218621602121309610321061a5a27382732173a051a62160212130321061a5a2732173507376a2843270324231a6212130321061a5a27382732173a621321061a52173a62121303210a27321732130321061a585732173213087a375a3a371 1 7 (-76084880933175) box27686_7_gram269 box27686_7_gram270
private theorem box27686_7_gram268_checked : box27686_7_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram268_run box27686_7_gram268_left_eq box27686_7_gram268_right_eq box27686_7_gram269_checked box27686_7_gram270_checked

def box27686_7_gram266 : Tree 12 := .split 6 0x63725371321087a175a1a471 3 7 (-23929224488543) box27686_7_gram267 box27686_7_gram268
private theorem box27686_7_gram266_checked : box27686_7_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram266_run box27686_7_gram266_left_eq box27686_7_gram266_right_eq box27686_7_gram267_checked box27686_7_gram268_checked

def box27686_7_gram260 : Tree 12 := .split 14 0x217332102173503121305371a941954140313270914375a143717031 1 10 (134803401766387) box27686_7_gram261 box27686_7_gram266
private theorem box27686_7_gram260_checked : box27686_7_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram260_run box27686_7_gram260_left_eq box27686_7_gram260_right_eq box27686_7_gram261_checked box27686_7_gram266_checked

def box27686_7_gram238 : Tree 12 := .split 2 0x437575a3 1 7 (-87828585099818) box27686_7_gram239 box27686_7_gram260
theorem box27686_7_gram238_checked : box27686_7_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram238_run box27686_7_gram238_left_eq box27686_7_gram238_right_eq box27686_7_gram239_checked box27686_7_gram260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
