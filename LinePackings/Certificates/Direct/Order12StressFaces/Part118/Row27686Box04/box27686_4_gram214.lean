module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram213_left.bind (run row27686Orientation.signs 4 0x3270437575a37031))).map Grid.toRows)
private def box27686_4_gram214_run0 : Option (Grid 12) := box27686_4_gram214_run0Rows.map Grid.ofRows
private theorem box27686_4_gram214_run0_eq : (box27686_4_gram213_left.bind (run row27686Orientation.signs 4 0x3270437575a37031)) = box27686_4_gram214_run0 := by decide +kernel

private theorem box27686_4_gram214_run : box27686_4_gram213_left.bind (run row27686Orientation.signs 4 0x3270437575a37031) = box27686_4_gram214_run0 :=
  box27686_4_gram214_run0_eq

private def box27686_4_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram214_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram214_left : Option (Grid 12) := box27686_4_gram214_leftRows.map Grid.ofRows
private theorem box27686_4_gram214_left_eq : splitChild? row27686Orientation.signs box27686_4_gram214_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram214_left := by decide +kernel

private def box27686_4_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram214_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram214_right : Option (Grid 12) := box27686_4_gram214_rightRows.map Grid.ofRows
private theorem box27686_4_gram214_right_eq : splitChild? row27686Orientation.signs box27686_4_gram214_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram214_right := by decide +kernel

private def box27686_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram214_left.bind (run row27686Orientation.signs 14 0x87938091983121309173327097409741843170314031914343717341))).map Grid.toRows)
private def box27686_4_gram215_run0 : Option (Grid 12) := box27686_4_gram215_run0Rows.map Grid.ofRows
private theorem box27686_4_gram215_run0_eq : (box27686_4_gram214_left.bind (run row27686Orientation.signs 14 0x87938091983121309173327097409741843170314031914343717341)) = box27686_4_gram215_run0 := by decide +kernel

private theorem box27686_4_gram215_run : box27686_4_gram214_left.bind (run row27686Orientation.signs 14 0x87938091983121309173327097409741843170314031914343717341) = box27686_4_gram215_run0 :=
  box27686_4_gram215_run0_eq

private def box27686_4_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram215_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram215_left : Option (Grid 12) := box27686_4_gram215_leftRows.map Grid.ofRows
private theorem box27686_4_gram215_left_eq : splitChild? row27686Orientation.signs box27686_4_gram215_run0 0 0 1 10 (133852244287610) false = box27686_4_gram215_left := by decide +kernel

private def box27686_4_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram215_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram215_right : Option (Grid 12) := box27686_4_gram215_rightRows.map Grid.ofRows
private theorem box27686_4_gram215_right_eq : splitChild? row27686Orientation.signs box27686_4_gram215_run0 0 0 1 10 (133852244287610) true = box27686_4_gram215_right := by decide +kernel

private def box27686_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram215_left.bind (run row27686Orientation.signs 12 0x84939840849398408493847187a380a3a341a041a471a371))).map Grid.toRows)
private def box27686_4_gram216_run0 : Option (Grid 12) := box27686_4_gram216_run0Rows.map Grid.ofRows
private theorem box27686_4_gram216_run0_eq : (box27686_4_gram215_left.bind (run row27686Orientation.signs 12 0x84939840849398408493847187a380a3a341a041a471a371)) = box27686_4_gram216_run0 := by decide +kernel

private theorem box27686_4_gram216_run : box27686_4_gram215_left.bind (run row27686Orientation.signs 12 0x84939840849398408493847187a380a3a341a041a471a371) = box27686_4_gram216_run0 :=
  box27686_4_gram216_run0_eq

private def box27686_4_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram216_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram216_left : Option (Grid 12) := box27686_4_gram216_leftRows.map Grid.ofRows
private theorem box27686_4_gram216_left_eq : splitChild? row27686Orientation.signs box27686_4_gram216_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram216_left := by decide +kernel

private def box27686_4_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram216_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram216_right : Option (Grid 12) := box27686_4_gram216_rightRows.map Grid.ofRows
private theorem box27686_4_gram216_right_eq : splitChild? row27686Orientation.signs box27686_4_gram216_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram216_right := by decide +kernel

private def box27686_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram216_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a083a471a3717341))).map Grid.toRows)
private def box27686_4_gram217_run0 : Option (Grid 12) := box27686_4_gram217_run0Rows.map Grid.ofRows
private theorem box27686_4_gram217_run0_eq : (box27686_4_gram216_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a083a471a3717341)) = box27686_4_gram217_run0 := by decide +kernel

private theorem box27686_4_gram217_run : box27686_4_gram216_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a083a471a3717341) = box27686_4_gram217_run0 :=
  box27686_4_gram217_run0_eq

def box27686_4_gram217 : Tree 12 := .close 9 0x40a880a4a09480a3a983a083a471a3717341
private theorem box27686_4_gram217_checked : box27686_4_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram216_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram217_run (by decide +kernel)

private def box27686_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram216_right.bind (run row27686Orientation.signs 13 0x817487a1817487a38493987387a19871a3714371874173419731))).map Grid.toRows)
private def box27686_4_gram218_run0 : Option (Grid 12) := box27686_4_gram218_run0Rows.map Grid.ofRows
private theorem box27686_4_gram218_run0_eq : (box27686_4_gram216_right.bind (run row27686Orientation.signs 13 0x817487a1817487a38493987387a19871a3714371874173419731)) = box27686_4_gram218_run0 := by decide +kernel

private theorem box27686_4_gram218_run : box27686_4_gram216_right.bind (run row27686Orientation.signs 13 0x817487a1817487a38493987387a19871a3714371874173419731) = box27686_4_gram218_run0 :=
  box27686_4_gram218_run0_eq

def box27686_4_gram218 : Tree 12 := .close 13 0x817487a1817487a38493987387a19871a3714371874173419731
private theorem box27686_4_gram218_checked : box27686_4_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram216_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram218_run (by decide +kernel)

def box27686_4_gram216 : Tree 12 := .split 12 0x84939840849398408493847187a380a3a341a041a471a371 1 7 (-98422629978494) box27686_4_gram217 box27686_4_gram218
private theorem box27686_4_gram216_checked : box27686_4_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram215_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram216_run box27686_4_gram216_left_eq box27686_4_gram216_right_eq box27686_4_gram217_checked box27686_4_gram218_checked

private def box27686_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram215_right.bind (run row27686Orientation.signs 8 0x80a384938471a04187a375a1a471a371))).map Grid.toRows)
private def box27686_4_gram219_run0 : Option (Grid 12) := box27686_4_gram219_run0Rows.map Grid.ofRows
private theorem box27686_4_gram219_run0_eq : (box27686_4_gram215_right.bind (run row27686Orientation.signs 8 0x80a384938471a04187a375a1a471a371)) = box27686_4_gram219_run0 := by decide +kernel

private theorem box27686_4_gram219_run : box27686_4_gram215_right.bind (run row27686Orientation.signs 8 0x80a384938471a04187a375a1a471a371) = box27686_4_gram219_run0 :=
  box27686_4_gram219_run0_eq

private def box27686_4_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram219_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram219_left : Option (Grid 12) := box27686_4_gram219_leftRows.map Grid.ofRows
private theorem box27686_4_gram219_left_eq : splitChild? row27686Orientation.signs box27686_4_gram219_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram219_left := by decide +kernel

private def box27686_4_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram219_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram219_right : Option (Grid 12) := box27686_4_gram219_rightRows.map Grid.ofRows
private theorem box27686_4_gram219_right_eq : splitChild? row27686Orientation.signs box27686_4_gram219_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram219_right := by decide +kernel

private def box27686_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram219_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b1939873b573a27352739731327097409140b398b794b783987387419731703140319740914087a3849375a1a37153714371734170319840))).map Grid.toRows)
private def box27686_4_gram220_run0 : Option (Grid 12) := box27686_4_gram220_run0Rows.map Grid.ofRows
private theorem box27686_4_gram220_run0_eq : (box27686_4_gram219_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b1939873b573a27352739731327097409140b398b794b783987387419731703140319740914087a3849375a1a37153714371734170319840)) = box27686_4_gram220_run0 := by decide +kernel

private def box27686_4_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram220_run0.bind (run row27686Orientation.signs 7 0x52b6b2a3b573ba32b732b781b398))).map Grid.toRows)
private def box27686_4_gram220_run32 : Option (Grid 12) := box27686_4_gram220_run32Rows.map Grid.ofRows
private theorem box27686_4_gram220_run32_eq : (box27686_4_gram220_run0.bind (run row27686Orientation.signs 7 0x52b6b2a3b573ba32b732b781b398)) = box27686_4_gram220_run32 := by decide +kernel

private theorem box27686_4_gram220_run : box27686_4_gram219_left.bind (run row27686Orientation.signs 39 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b1939873b573a27352739731327097409140b398b794b783987387419731703140319740914087a3849375a1a37153714371734170319840) = box27686_4_gram220_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b1939873b573a27352739731327097409140b398b794b783987387419731703140319740914087a3849375a1a37153714371734170319840 box27686_4_gram220_run0_eq (box27686_4_gram220_run32_eq)

def box27686_4_gram220 : Tree 12 := .close 39 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b1939873b573a27352739731327097409140b398b794b783987387419731703140319740914087a3849375a1a37153714371734170319840
private theorem box27686_4_gram220_checked : box27686_4_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram220_run (by decide +kernel)

private def box27686_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram219_right.bind (run row27686Orientation.signs 32 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173217397319740914021303210b398b794b78398732173904387419731703140313270974091402130321087a384932173904375a1a37153714371734170319840))).map Grid.toRows)
private def box27686_4_gram221_run0 : Option (Grid 12) := box27686_4_gram221_run0Rows.map Grid.ofRows
private theorem box27686_4_gram221_run0_eq : (box27686_4_gram219_right.bind (run row27686Orientation.signs 32 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173217397319740914021303210b398b794b78398732173904387419731703140313270974091402130321087a384932173904375a1a37153714371734170319840)) = box27686_4_gram221_run0 := by decide +kernel

private def box27686_4_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram221_run0.bind (run row27686Orientation.signs 28 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173))).map Grid.toRows)
private def box27686_4_gram221_run32 : Option (Grid 12) := box27686_4_gram221_run32Rows.map Grid.ofRows
private theorem box27686_4_gram221_run32_eq : (box27686_4_gram221_run0.bind (run row27686Orientation.signs 28 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173)) = box27686_4_gram221_run32 := by decide +kernel

private theorem box27686_4_gram221_run : box27686_4_gram219_right.bind (run row27686Orientation.signs 60 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173217397319740914021303210b398b794b78398732173904387419731703140313270974091402130321087a384932173904375a1a37153714371734170319840) = box27686_4_gram221_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173217397319740914021303210b398b794b78398732173904387419731703140313270974091402130321087a384932173904375a1a37153714371734170319840 box27686_4_gram221_run0_eq (box27686_4_gram221_run32_eq)

def box27686_4_gram221 : Tree 12 := .close 60 0xb162615221303210b2a852b6b265b2a3b573a273827352732173ba32b78121303210b398b198b265b7948793b1939873b573a27352739173217397319740914021303210b398b794b78398732173904387419731703140313270974091402130321087a384932173904375a1a37153714371734170319840
private theorem box27686_4_gram221_checked : box27686_4_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram221_run (by decide +kernel)

def box27686_4_gram219 : Tree 12 := .split 8 0x80a384938471a04187a375a1a471a371 1 7 (-98422629978494) box27686_4_gram220 box27686_4_gram221
private theorem box27686_4_gram219_checked : box27686_4_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram219_run box27686_4_gram219_left_eq box27686_4_gram219_right_eq box27686_4_gram220_checked box27686_4_gram221_checked

def box27686_4_gram215 : Tree 12 := .split 14 0x87938091983121309173327097409741843170314031914343717341 1 10 (133852244287610) box27686_4_gram216 box27686_4_gram219
private theorem box27686_4_gram215_checked : box27686_4_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram215_run box27686_4_gram215_left_eq box27686_4_gram215_right_eq box27686_4_gram216_checked box27686_4_gram219_checked

private def box27686_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram214_right.bind (run row27686Orientation.signs 14 0x983191402130403192303210a97487a321739143a471a37143719731))).map Grid.toRows)
private def box27686_4_gram222_run0 : Option (Grid 12) := box27686_4_gram222_run0Rows.map Grid.ofRows
private theorem box27686_4_gram222_run0_eq : (box27686_4_gram214_right.bind (run row27686Orientation.signs 14 0x983191402130403192303210a97487a321739143a471a37143719731)) = box27686_4_gram222_run0 := by decide +kernel

private theorem box27686_4_gram222_run : box27686_4_gram214_right.bind (run row27686Orientation.signs 14 0x983191402130403192303210a97487a321739143a471a37143719731) = box27686_4_gram222_run0 :=
  box27686_4_gram222_run0_eq

private def box27686_4_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram222_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram222_left : Option (Grid 12) := box27686_4_gram222_leftRows.map Grid.ofRows
private theorem box27686_4_gram222_left_eq : splitChild? row27686Orientation.signs box27686_4_gram222_run0 0 0 1 10 (133852244287610) false = box27686_4_gram222_left := by decide +kernel

private def box27686_4_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram222_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram222_right : Option (Grid 12) := box27686_4_gram222_rightRows.map Grid.ofRows
private theorem box27686_4_gram222_right_eq : splitChild? row27686Orientation.signs box27686_4_gram222_run0 0 0 1 10 (133852244287610) true = box27686_4_gram222_right := by decide +kernel

private def box27686_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram222_left.bind (run row27686Orientation.signs 18 0x213032102173615221306320321052732173537121303210217387a175a1a47121303210))).map Grid.toRows)
private def box27686_4_gram223_run0 : Option (Grid 12) := box27686_4_gram223_run0Rows.map Grid.ofRows
private theorem box27686_4_gram223_run0_eq : (box27686_4_gram222_left.bind (run row27686Orientation.signs 18 0x213032102173615221306320321052732173537121303210217387a175a1a47121303210)) = box27686_4_gram223_run0 := by decide +kernel

private theorem box27686_4_gram223_run : box27686_4_gram222_left.bind (run row27686Orientation.signs 18 0x213032102173615221306320321052732173537121303210217387a175a1a47121303210) = box27686_4_gram223_run0 :=
  box27686_4_gram223_run0_eq

private def box27686_4_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram223_run0 0 0 3 7 (-25255047837343) false).map Grid.toRows)
private def box27686_4_gram223_left : Option (Grid 12) := box27686_4_gram223_leftRows.map Grid.ofRows
private theorem box27686_4_gram223_left_eq : splitChild? row27686Orientation.signs box27686_4_gram223_run0 0 0 3 7 (-25255047837343) false = box27686_4_gram223_left := by decide +kernel

private def box27686_4_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram223_run0 0 0 3 7 (-25255047837343) true).map Grid.toRows)
private def box27686_4_gram223_right : Option (Grid 12) := box27686_4_gram223_rightRows.map Grid.ofRows
private theorem box27686_4_gram223_right_eq : splitChild? row27686Orientation.signs box27686_4_gram223_run0 0 0 3 7 (-25255047837343) true = box27686_4_gram223_right := by decide +kernel

private def box27686_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram223_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_4_gram224_run0 : Option (Grid 12) := box27686_4_gram224_run0Rows.map Grid.ofRows
private theorem box27686_4_gram224_run0_eq : (box27686_4_gram223_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_4_gram224_run0 := by decide +kernel

private theorem box27686_4_gram224_run : box27686_4_gram223_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_4_gram224_run0 :=
  box27686_4_gram224_run0_eq

def box27686_4_gram224 : Tree 12 := .close 1 0x3174
private theorem box27686_4_gram224_checked : box27686_4_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram223_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram224_run (by decide +kernel)

private def box27686_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram223_right.bind (run row27686Orientation.signs 32 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610321061a5a2738273a62160212130321061a5a2732173a07376a27032a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173a371))).map Grid.toRows)
private def box27686_4_gram225_run0 : Option (Grid 12) := box27686_4_gram225_run0Rows.map Grid.ofRows
private theorem box27686_4_gram225_run0_eq : (box27686_4_gram223_right.bind (run row27686Orientation.signs 32 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610321061a5a2738273a62160212130321061a5a2732173a07376a27032a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173a371)) = box27686_4_gram225_run0 := by decide +kernel

private def box27686_4_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram225_run0.bind (run row27686Orientation.signs 30 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610))).map Grid.toRows)
private def box27686_4_gram225_run32 : Option (Grid 12) := box27686_4_gram225_run32Rows.map Grid.ofRows
private theorem box27686_4_gram225_run32_eq : (box27686_4_gram225_run0.bind (run row27686Orientation.signs 30 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610)) = box27686_4_gram225_run32 := by decide +kernel

private theorem box27686_4_gram225_run : box27686_4_gram223_right.bind (run row27686Orientation.signs 62 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610321061a5a2738273a62160212130321061a5a2732173a07376a27032a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173a371) = box27686_4_gram225_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610321061a5a2738273a62160212130321061a5a2732173a07376a27032a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173a371 box27686_4_gram225_run0_eq (box27686_4_gram225_run32_eq)

private def box27686_4_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram225_run32 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram225_left : Option (Grid 12) := box27686_4_gram225_leftRows.map Grid.ofRows
private theorem box27686_4_gram225_left_eq : splitChild? row27686Orientation.signs box27686_4_gram225_run32 0 0 1 7 (-74802887105749) false = box27686_4_gram225_left := by decide +kernel

private def box27686_4_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram225_run32 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram225_right : Option (Grid 12) := box27686_4_gram225_rightRows.map Grid.ofRows
private theorem box27686_4_gram225_right_eq : splitChild? row27686Orientation.signs box27686_4_gram225_run32 0 0 1 7 (-74802887105749) true = box27686_4_gram225_right := by decide +kernel

private def box27686_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram225_left.bind (run row27686Orientation.signs 16 0x9762769196717621974097a392a3a983914376929871a3714371974197317031))).map Grid.toRows)
private def box27686_4_gram226_run0 : Option (Grid 12) := box27686_4_gram226_run0Rows.map Grid.ofRows
private theorem box27686_4_gram226_run0_eq : (box27686_4_gram225_left.bind (run row27686Orientation.signs 16 0x9762769196717621974097a392a3a983914376929871a3714371974197317031)) = box27686_4_gram226_run0 := by decide +kernel

private theorem box27686_4_gram226_run : box27686_4_gram225_left.bind (run row27686Orientation.signs 16 0x9762769196717621974097a392a3a983914376929871a3714371974197317031) = box27686_4_gram226_run0 :=
  box27686_4_gram226_run0_eq

def box27686_4_gram226 : Tree 12 := .close 16 0x9762769196717621974097a392a3a983914376929871a3714371974197317031
private theorem box27686_4_gram226_checked : box27686_4_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram226_run (by decide +kernel)

private def box27686_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram225_right.bind (run row27686Orientation.signs 32 0x9761762161909740914021309610321061a590a3a693a9832173a073985395439143607295627632967185715471a37163715371437197419731703176216321))).map Grid.toRows)
private def box27686_4_gram227_run0 : Option (Grid 12) := box27686_4_gram227_run0Rows.map Grid.ofRows
private theorem box27686_4_gram227_run0_eq : (box27686_4_gram225_right.bind (run row27686Orientation.signs 32 0x9761762161909740914021309610321061a590a3a693a9832173a073985395439143607295627632967185715471a37163715371437197419731703176216321)) = box27686_4_gram227_run0 := by decide +kernel

private theorem box27686_4_gram227_run : box27686_4_gram225_right.bind (run row27686Orientation.signs 32 0x9761762161909740914021309610321061a590a3a693a9832173a073985395439143607295627632967185715471a37163715371437197419731703176216321) = box27686_4_gram227_run0 :=
  box27686_4_gram227_run0_eq

def box27686_4_gram227 : Tree 12 := .close 32 0x9761762161909740914021309610321061a590a3a693a9832173a073985395439143607295627632967185715471a37163715371437197419731703176216321
private theorem box27686_4_gram227_checked : box27686_4_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram227_run (by decide +kernel)

def box27686_4_gram225 : Tree 12 := .split 62 0x98b692a3a9838621a940961086b998b6826186b998b661a5961086b998b68621a02160218261a6218621823021307032809198b661a5a62186219610321061a5a2738273a62160212130321061a5a2732173a07376a27032a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173a371 1 7 (-74802887105749) box27686_4_gram226 box27686_4_gram227
private theorem box27686_4_gram225_checked : box27686_4_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram223_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram225_run box27686_4_gram225_left_eq box27686_4_gram225_right_eq box27686_4_gram226_checked box27686_4_gram227_checked

def box27686_4_gram223 : Tree 12 := .split 18 0x213032102173615221306320321052732173537121303210217387a175a1a47121303210 3 7 (-25255047837343) box27686_4_gram224 box27686_4_gram225
private theorem box27686_4_gram223_checked : box27686_4_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram222_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram223_run box27686_4_gram223_left_eq box27686_4_gram223_right_eq box27686_4_gram224_checked box27686_4_gram225_checked

private def box27686_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram222_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a273a621321061a5a62121303210a273217321303210217361522130321052732173537121303210217375a1a37121303210))).map Grid.toRows)
private def box27686_4_gram228_run0 : Option (Grid 12) := box27686_4_gram228_run0Rows.map Grid.ofRows
private theorem box27686_4_gram228_run0_eq : (box27686_4_gram222_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a273a621321061a5a62121303210a273217321303210217361522130321052732173537121303210217375a1a37121303210)) = box27686_4_gram228_run0 := by decide +kernel

private theorem box27686_4_gram228_run : box27686_4_gram222_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a273a621321061a5a62121303210a273217321303210217361522130321052732173537121303210217375a1a37121303210) = box27686_4_gram228_run0 :=
  box27686_4_gram228_run0_eq

private def box27686_4_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram228_run0 0 0 3 7 (-25255047837343) false).map Grid.toRows)
private def box27686_4_gram228_left : Option (Grid 12) := box27686_4_gram228_leftRows.map Grid.ofRows
private theorem box27686_4_gram228_left_eq : splitChild? row27686Orientation.signs box27686_4_gram228_run0 0 0 3 7 (-25255047837343) false = box27686_4_gram228_left := by decide +kernel

private def box27686_4_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram228_run0 0 0 3 7 (-25255047837343) true).map Grid.toRows)
private def box27686_4_gram228_right : Option (Grid 12) := box27686_4_gram228_rightRows.map Grid.ofRows
private theorem box27686_4_gram228_right_eq : splitChild? row27686Orientation.signs box27686_4_gram228_run0 0 0 3 7 (-25255047837343) true = box27686_4_gram228_right := by decide +kernel

private def box27686_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram228_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_4_gram229_run0 : Option (Grid 12) := box27686_4_gram229_run0Rows.map Grid.ofRows
private theorem box27686_4_gram229_run0_eq : (box27686_4_gram228_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_4_gram229_run0 := by decide +kernel

private theorem box27686_4_gram229_run : box27686_4_gram228_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_4_gram229_run0 :=
  box27686_4_gram229_run0_eq

def box27686_4_gram229 : Tree 12 := .close 1 0x3174
private theorem box27686_4_gram229_checked : box27686_4_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram229_run (by decide +kernel)

private def box27686_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram228_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632198409610321086b998b661a58493827380736372607284327032809182614231a62186217621602121309610321061a5a2738273217376a2a62160212130321087a3a2732173a371))).map Grid.toRows)
private def box27686_4_gram230_run0 : Option (Grid 12) := box27686_4_gram230_run0Rows.map Grid.ofRows
private theorem box27686_4_gram230_run0_eq : (box27686_4_gram228_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632198409610321086b998b661a58493827380736372607284327032809182614231a62186217621602121309610321061a5a2738273217376a2a62160212130321087a3a2732173a371)) = box27686_4_gram230_run0 := by decide +kernel

private def box27686_4_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram230_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68621632198409610321086b9))).map Grid.toRows)
private def box27686_4_gram230_run32 : Option (Grid 12) := box27686_4_gram230_run32Rows.map Grid.ofRows
private theorem box27686_4_gram230_run32_eq : (box27686_4_gram230_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68621632198409610321086b9)) = box27686_4_gram230_run32 := by decide +kernel

private theorem box27686_4_gram230_run : box27686_4_gram228_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b68621632198409610321086b998b661a58493827380736372607284327032809182614231a62186217621602121309610321061a5a2738273217376a2a62160212130321087a3a2732173a371) = box27686_4_gram230_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b68621632198409610321086b998b661a58493827380736372607284327032809182614231a62186217621602121309610321061a5a2738273217376a2a62160212130321087a3a2732173a371 box27686_4_gram230_run0_eq (box27686_4_gram230_run32_eq)

def box27686_4_gram230 : Tree 12 := .close 42 0x63b996b8b39898b68621632198409610321086b998b661a58493827380736372607284327032809182614231a62186217621602121309610321061a5a2738273217376a2a62160212130321087a3a2732173a371
private theorem box27686_4_gram230_checked : box27686_4_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram230_run (by decide +kernel)

def box27686_4_gram228 : Tree 12 := .split 28 0x61a5a62161a5a273a621321061a5a62121303210a273217321303210217361522130321052732173537121303210217375a1a37121303210 3 7 (-25255047837343) box27686_4_gram229 box27686_4_gram230
private theorem box27686_4_gram228_checked : box27686_4_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram222_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram228_run box27686_4_gram228_left_eq box27686_4_gram228_right_eq box27686_4_gram229_checked box27686_4_gram230_checked

def box27686_4_gram222 : Tree 12 := .split 14 0x983191402130403192303210a97487a321739143a471a37143719731 1 10 (133852244287610) box27686_4_gram223 box27686_4_gram228
private theorem box27686_4_gram222_checked : box27686_4_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram222_run box27686_4_gram222_left_eq box27686_4_gram222_right_eq box27686_4_gram223_checked box27686_4_gram228_checked

def box27686_4_gram214 : Tree 12 := .split 4 0x3270437575a37031 1 7 (-86612758542121) box27686_4_gram215 box27686_4_gram222
theorem box27686_4_gram214_checked : box27686_4_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram214_run box27686_4_gram214_left_eq box27686_4_gram214_right_eq box27686_4_gram215_checked box27686_4_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
