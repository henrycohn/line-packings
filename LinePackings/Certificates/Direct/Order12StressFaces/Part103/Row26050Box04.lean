module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26050_4_start : Option (Grid 12) := box26050_4_startRows.map Grid.ofRows
private theorem box26050_4_start_eq : (some (angleStart row26050Pattern row26050Cuts (205265626766245, 205635062673177))) = box26050_4_start := by decide +kernel

private def box26050_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_start.bind (run row26050Orientation.signs 21 0x3271213032109271327121303210327121303210743021303210a19454a38493a8533271439021303210))).map Grid.toRows)
private def box26050_4_gram0_run0 : Option (Grid 12) := box26050_4_gram0_run0Rows.map Grid.ofRows
private theorem box26050_4_gram0_run0_eq : (box26050_4_start.bind (run row26050Orientation.signs 21 0x3271213032109271327121303210327121303210743021303210a19454a38493a8533271439021303210)) = box26050_4_gram0_run0 := by decide +kernel

private theorem box26050_4_gram0_run : box26050_4_start.bind (run row26050Orientation.signs 21 0x3271213032109271327121303210327121303210743021303210a19454a38493a8533271439021303210) = box26050_4_gram0_run0 :=
  box26050_4_gram0_run0_eq

private def box26050_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram0_run0 0 0 3 6 (-111770001300544) false).map Grid.toRows)
private def box26050_4_gram0_left : Option (Grid 12) := box26050_4_gram0_leftRows.map Grid.ofRows
private theorem box26050_4_gram0_left_eq : splitChild? row26050Orientation.signs box26050_4_gram0_run0 0 0 3 6 (-111770001300544) false = box26050_4_gram0_left := by decide +kernel

private def box26050_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram0_run0 0 0 3 6 (-111770001300544) true).map Grid.toRows)
private def box26050_4_gram0_right : Option (Grid 12) := box26050_4_gram0_rightRows.map Grid.ofRows
private theorem box26050_4_gram0_right_eq : splitChild? row26050Orientation.signs box26050_4_gram0_run0 0 0 3 6 (-111770001300544) true = box26050_4_gram0_right := by decide +kernel

private def box26050_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram0_left.bind (run row26050Orientation.signs 20 0x81b585939863b1826371826195419531213032106197918661939783768361733271872121303210))).map Grid.toRows)
private def box26050_4_gram1_run0 : Option (Grid 12) := box26050_4_gram1_run0Rows.map Grid.ofRows
private theorem box26050_4_gram1_run0_eq : (box26050_4_gram0_left.bind (run row26050Orientation.signs 20 0x81b585939863b1826371826195419531213032106197918661939783768361733271872121303210)) = box26050_4_gram1_run0 := by decide +kernel

private theorem box26050_4_gram1_run : box26050_4_gram0_left.bind (run row26050Orientation.signs 20 0x81b585939863b1826371826195419531213032106197918661939783768361733271872121303210) = box26050_4_gram1_run0 :=
  box26050_4_gram1_run0_eq

def box26050_4_gram1 : Tree 12 := .close 20 0x81b585939863b1826371826195419531213032106197918661939783768361733271872121303210
private theorem box26050_4_gram1_checked : box26050_4_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_4_gram1_run (by decide +kernel)

private def box26050_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram0_right.bind (run row26050Orientation.signs 19 0x928021303210a8b7b9a7a9748073b372ba32827132718721749021303210a273327121303210))).map Grid.toRows)
private def box26050_4_gram2_run0 : Option (Grid 12) := box26050_4_gram2_run0Rows.map Grid.ofRows
private theorem box26050_4_gram2_run0_eq : (box26050_4_gram0_right.bind (run row26050Orientation.signs 19 0x928021303210a8b7b9a7a9748073b372ba32827132718721749021303210a273327121303210)) = box26050_4_gram2_run0 := by decide +kernel

private theorem box26050_4_gram2_run : box26050_4_gram0_right.bind (run row26050Orientation.signs 19 0x928021303210a8b7b9a7a9748073b372ba32827132718721749021303210a273327121303210) = box26050_4_gram2_run0 :=
  box26050_4_gram2_run0_eq

private def box26050_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram2_run0 0 0 0 6 (75648530870631) false).map Grid.toRows)
private def box26050_4_gram2_left : Option (Grid 12) := box26050_4_gram2_leftRows.map Grid.ofRows
private theorem box26050_4_gram2_left_eq : splitChild? row26050Orientation.signs box26050_4_gram2_run0 0 0 0 6 (75648530870631) false = box26050_4_gram2_left := by decide +kernel

private def box26050_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram2_run0 0 0 0 6 (75648530870631) true).map Grid.toRows)
private def box26050_4_gram2_right : Option (Grid 12) := box26050_4_gram2_rightRows.map Grid.ofRows
private theorem box26050_4_gram2_right_eq : splitChild? row26050Orientation.signs box26050_4_gram2_run0 0 0 0 6 (75648530870631) true = box26050_4_gram2_right := by decide +kernel

private def box26050_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860))).map Grid.toRows)
private def box26050_4_gram3_run0 : Option (Grid 12) := box26050_4_gram3_run0Rows.map Grid.ofRows
private theorem box26050_4_gram3_run0_eq : (box26050_4_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860)) = box26050_4_gram3_run0 := by decide +kernel

private theorem box26050_4_gram3_run : box26050_4_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860) = box26050_4_gram3_run0 :=
  box26050_4_gram3_run0_eq

def box26050_4_gram3 : Tree 12 := .close 4 0x9762769092809860
private theorem box26050_4_gram3_checked : box26050_4_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_4_gram3_run (by decide +kernel)

private theorem box26050_4_gram4_run : box26050_4_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_4_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_4_gram2_right

private def box26050_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram2_right 0 0 3 6 (-64837470614227) false).map Grid.toRows)
private def box26050_4_gram4_left : Option (Grid 12) := box26050_4_gram4_leftRows.map Grid.ofRows
private theorem box26050_4_gram4_left_eq : splitChild? row26050Orientation.signs box26050_4_gram2_right 0 0 3 6 (-64837470614227) false = box26050_4_gram4_left := by decide +kernel

private def box26050_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram2_right 0 0 3 6 (-64837470614227) true).map Grid.toRows)
private def box26050_4_gram4_right : Option (Grid 12) := box26050_4_gram4_rightRows.map Grid.ofRows
private theorem box26050_4_gram4_right_eq : splitChild? row26050Orientation.signs box26050_4_gram2_right 0 0 3 6 (-64837470614227) true = box26050_4_gram4_right := by decide +kernel

private def box26050_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram4_left.bind (run row26050Orientation.signs 12 0xb451b18585b1b18585b1b185b471b1828261619361739863))).map Grid.toRows)
private def box26050_4_gram5_run0 : Option (Grid 12) := box26050_4_gram5_run0Rows.map Grid.ofRows
private theorem box26050_4_gram5_run0_eq : (box26050_4_gram4_left.bind (run row26050Orientation.signs 12 0xb451b18585b1b18585b1b185b471b1828261619361739863)) = box26050_4_gram5_run0 := by decide +kernel

private theorem box26050_4_gram5_run : box26050_4_gram4_left.bind (run row26050Orientation.signs 12 0xb451b18585b1b18585b1b185b471b1828261619361739863) = box26050_4_gram5_run0 :=
  box26050_4_gram5_run0_eq

private def box26050_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram5_run0 0 0 0 6 (103864293481401) false).map Grid.toRows)
private def box26050_4_gram5_left : Option (Grid 12) := box26050_4_gram5_leftRows.map Grid.ofRows
private theorem box26050_4_gram5_left_eq : splitChild? row26050Orientation.signs box26050_4_gram5_run0 0 0 0 6 (103864293481401) false = box26050_4_gram5_left := by decide +kernel

private def box26050_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_4_gram5_run0 0 0 0 6 (103864293481401) true).map Grid.toRows)
private def box26050_4_gram5_right : Option (Grid 12) := box26050_4_gram5_rightRows.map Grid.ofRows
private theorem box26050_4_gram5_right_eq : splitChild? row26050Orientation.signs box26050_4_gram5_run0 0 0 0 6 (103864293481401) true = box26050_4_gram5_right := by decide +kernel

private def box26050_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram5_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a87187618261872184b07690b4906180218097606197b0978296709691869076a19481937093b983a9839783b0827621849092809180618098608260))).map Grid.toRows)
private def box26050_4_gram6_run0 : Option (Grid 12) := box26050_4_gram6_run0Rows.map Grid.ofRows
private theorem box26050_4_gram6_run0_eq : (box26050_4_gram5_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a87187618261872184b07690b4906180218097606197b0978296709691869076a19481937093b983a9839783b0827621849092809180618098608260)) = box26050_4_gram6_run0 := by decide +kernel

private def box26050_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram6_run0.bind (run row26050Orientation.signs 3 0xa0848073a072))).map Grid.toRows)
private def box26050_4_gram6_run32 : Option (Grid 12) := box26050_4_gram6_run32Rows.map Grid.ofRows
private theorem box26050_4_gram6_run32_eq : (box26050_4_gram6_run0.bind (run row26050Orientation.signs 3 0xa0848073a072)) = box26050_4_gram6_run32 := by decide +kernel

private theorem box26050_4_gram6_run : box26050_4_gram5_left.bind (run row26050Orientation.signs 35 0xa0848073a072a2814081a87187618261872184b07690b4906180218097606197b0978296709691869076a19481937093b983a9839783b0827621849092809180618098608260) = box26050_4_gram6_run32 :=
  run_from_eq row26050Orientation.signs 32 3 0xa0848073a072a2814081a87187618261872184b07690b4906180218097606197b0978296709691869076a19481937093b983a9839783b0827621849092809180618098608260 box26050_4_gram6_run0_eq (box26050_4_gram6_run32_eq)

def box26050_4_gram6 : Tree 12 := .close 35 0xa0848073a072a2814081a87187618261872184b07690b4906180218097606197b0978296709691869076a19481937093b983a9839783b0827621849092809180618098608260
private theorem box26050_4_gram6_checked : box26050_4_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_4_gram6_run (by decide +kernel)

private def box26050_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram5_right.bind (run row26050Orientation.signs 32 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b49092802180b9408296b983b082b372b451845192803210b9a782969276b185a9749783b18285b1b4718261872184907490928021808260b18260828062706282616120))).map Grid.toRows)
private def box26050_4_gram7_run0 : Option (Grid 12) := box26050_4_gram7_run0Rows.map Grid.ofRows
private theorem box26050_4_gram7_run0_eq : (box26050_4_gram5_right.bind (run row26050Orientation.signs 32 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b49092802180b9408296b983b082b372b451845192803210b9a782969276b185a9749783b18285b1b4718261872184907490928021808260b18260828062706282616120)) = box26050_4_gram7_run0 := by decide +kernel

private def box26050_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram7_run0.bind (run row26050Orientation.signs 30 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b4909280))).map Grid.toRows)
private def box26050_4_gram7_run32 : Option (Grid 12) := box26050_4_gram7_run32Rows.map Grid.ofRows
private theorem box26050_4_gram7_run32_eq : (box26050_4_gram7_run0.bind (run row26050Orientation.signs 30 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b4909280)) = box26050_4_gram7_run32 := by decide +kernel

private theorem box26050_4_gram7_run : box26050_4_gram5_right.bind (run row26050Orientation.signs 62 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b49092802180b9408296b983b082b372b451845192803210b9a782969276b185a9749783b18285b1b4718261872184907490928021808260b18260828062706282616120) = box26050_4_gram7_run32 :=
  run_from_eq row26050Orientation.signs 32 30 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b49092802180b9408296b983b082b372b451845192803210b9a782969276b185a9749783b18285b1b4718261872184907490928021808260b18260828062706282616120 box26050_4_gram7_run0_eq (box26050_4_gram7_run32_eq)

def box26050_4_gram7 : Tree 12 := .close 62 0xa084a072a2814081a871a82121808296a18484b0849092809840a8b7ba3240813271b4518721b32184b0b480218032108296a273b182b082b49092802180b9408296b983b082b372b451845192803210b9a782969276b185a9749783b18285b1b4718261872184907490928021808260b18260828062706282616120
private theorem box26050_4_gram7_checked : box26050_4_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box26050_4_gram7_run (by decide +kernel)

def box26050_4_gram5 : Tree 12 := .split 12 0xb451b18585b1b18585b1b185b471b1828261619361739863 0 6 (103864293481401) box26050_4_gram6 box26050_4_gram7
private theorem box26050_4_gram5_checked : box26050_4_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_4_gram5_run box26050_4_gram5_left_eq box26050_4_gram5_right_eq box26050_4_gram6_checked box26050_4_gram7_checked

private def box26050_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_4_gram4_right.bind (run row26050Orientation.signs 29 0x80a4a894a084a974986380636082a0727481a281408184902180743063986098a8b7829692868073986387634081849092806398829692869863))).map Grid.toRows)
private def box26050_4_gram8_run0 : Option (Grid 12) := box26050_4_gram8_run0Rows.map Grid.ofRows
private theorem box26050_4_gram8_run0_eq : (box26050_4_gram4_right.bind (run row26050Orientation.signs 29 0x80a4a894a084a974986380636082a0727481a281408184902180743063986098a8b7829692868073986387634081849092806398829692869863)) = box26050_4_gram8_run0 := by decide +kernel

private theorem box26050_4_gram8_run : box26050_4_gram4_right.bind (run row26050Orientation.signs 29 0x80a4a894a084a974986380636082a0727481a281408184902180743063986098a8b7829692868073986387634081849092806398829692869863) = box26050_4_gram8_run0 :=
  box26050_4_gram8_run0_eq

def box26050_4_gram8 : Tree 12 := .close 29 0x80a4a894a084a974986380636082a0727481a281408184902180743063986098a8b7829692868073986387634081849092806398829692869863
private theorem box26050_4_gram8_checked : box26050_4_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_4_gram8_run (by decide +kernel)

def box26050_4_gram4 : Tree 12 := .split 0 0x0 3 6 (-64837470614227) box26050_4_gram5 box26050_4_gram8
private theorem box26050_4_gram4_checked : box26050_4_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_4_gram4_run box26050_4_gram4_left_eq box26050_4_gram4_right_eq box26050_4_gram5_checked box26050_4_gram8_checked

def box26050_4_gram2 : Tree 12 := .split 19 0x928021303210a8b7b9a7a9748073b372ba32827132718721749021303210a273327121303210 0 6 (75648530870631) box26050_4_gram3 box26050_4_gram4
private theorem box26050_4_gram2_checked : box26050_4_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_4_gram2_run box26050_4_gram2_left_eq box26050_4_gram2_right_eq box26050_4_gram3_checked box26050_4_gram4_checked

def box26050_4_gram0 : Tree 12 := .split 21 0x3271213032109271327121303210327121303210743021303210a19454a38493a8533271439021303210 3 6 (-111770001300544) box26050_4_gram1 box26050_4_gram2
private theorem box26050_4_gram0_checked : box26050_4_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_4_start = true :=
  Tree.checkToFrom_split_eq box26050_4_gram0_run box26050_4_gram0_left_eq box26050_4_gram0_right_eq box26050_4_gram1_checked box26050_4_gram2_checked

def box26050_4 : CoherenceTree 12 := .box box26050_4_gram0

theorem box26050_4_checked : box26050_4.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26050_4_gram0)
    box26050_4_start_eq box26050_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
