module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box28716_6_start : Option (Grid 12) := box28716_6_startRows.map Grid.ofRows
private theorem box28716_6_start_eq : (some (angleStart row28716Pattern row28716Cuts (208590549928640, 208959985835573))) = box28716_6_start := by decide +kernel

private def box28716_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_start.bind (run row28716Orientation.signs 22 0xb9a891a3a983a85385ba53baa1b5ba53a85385ba53bab198a5b3b9a391a3ba53a853a15385bab3a5b1a5a5b3))).map Grid.toRows)
private def box28716_6_gram0_run0 : Option (Grid 12) := box28716_6_gram0_run0Rows.map Grid.ofRows
private theorem box28716_6_gram0_run0_eq : (box28716_6_start.bind (run row28716Orientation.signs 22 0xb9a891a3a983a85385ba53baa1b5ba53a85385ba53bab198a5b3b9a391a3ba53a853a15385bab3a5b1a5a5b3)) = box28716_6_gram0_run0 := by decide +kernel

private theorem box28716_6_gram0_run : box28716_6_start.bind (run row28716Orientation.signs 22 0xb9a891a3a983a85385ba53baa1b5ba53a85385ba53bab198a5b3b9a391a3ba53a853a15385bab3a5b1a5a5b3) = box28716_6_gram0_run0 :=
  box28716_6_gram0_run0_eq

private def box28716_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram0_run0 0 0 4 8 (-97622955325452) false).map Grid.toRows)
private def box28716_6_gram0_left : Option (Grid 12) := box28716_6_gram0_leftRows.map Grid.ofRows
private theorem box28716_6_gram0_left_eq : splitChild? row28716Orientation.signs box28716_6_gram0_run0 0 0 4 8 (-97622955325452) false = box28716_6_gram0_left := by decide +kernel

private def box28716_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram0_run0 0 0 4 8 (-97622955325452) true).map Grid.toRows)
private def box28716_6_gram0_right : Option (Grid 12) := box28716_6_gram0_rightRows.map Grid.ofRows
private theorem box28716_6_gram0_right_eq : splitChild? row28716Orientation.signs box28716_6_gram0_run0 0 0 4 8 (-97622955325452) true = box28716_6_gram0_right := by decide +kernel

private def box28716_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram0_left.bind (run row28716Orientation.signs 30 0x961061a890a6a0968693a143634260426491429160916341324140319421432194a03240321061a8428743a582914291409194815481438194a02190))).map Grid.toRows)
private def box28716_6_gram1_run0 : Option (Grid 12) := box28716_6_gram1_run0Rows.map Grid.ofRows
private theorem box28716_6_gram1_run0_eq : (box28716_6_gram0_left.bind (run row28716Orientation.signs 30 0x961061a890a6a0968693a143634260426491429160916341324140319421432194a03240321061a8428743a582914291409194815481438194a02190)) = box28716_6_gram1_run0 := by decide +kernel

private theorem box28716_6_gram1_run : box28716_6_gram0_left.bind (run row28716Orientation.signs 30 0x961061a890a6a0968693a143634260426491429160916341324140319421432194a03240321061a8428743a582914291409194815481438194a02190) = box28716_6_gram1_run0 :=
  box28716_6_gram1_run0_eq

def box28716_6_gram1 : Tree 12 := .close 30 0x961061a890a6a0968693a143634260426491429160916341324140319421432194a03240321061a8428743a582914291409194815481438194a02190
private theorem box28716_6_gram1_checked : box28716_6_gram1.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box28716_6_gram1_run (by decide +kernel)

private def box28716_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram0_right.bind (run row28716Orientation.signs 18 0x2197b287a1b58291b19891a3a1b582712190b19891a3a1b5b19891a3a1b571b4b784b198))).map Grid.toRows)
private def box28716_6_gram2_run0 : Option (Grid 12) := box28716_6_gram2_run0Rows.map Grid.ofRows
private theorem box28716_6_gram2_run0_eq : (box28716_6_gram0_right.bind (run row28716Orientation.signs 18 0x2197b287a1b58291b19891a3a1b582712190b19891a3a1b5b19891a3a1b571b4b784b198)) = box28716_6_gram2_run0 := by decide +kernel

private theorem box28716_6_gram2_run : box28716_6_gram0_right.bind (run row28716Orientation.signs 18 0x2197b287a1b58291b19891a3a1b582712190b19891a3a1b5b19891a3a1b571b4b784b198) = box28716_6_gram2_run0 :=
  box28716_6_gram2_run0_eq

private def box28716_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram2_run0 0 0 3 4 (117605883608446) false).map Grid.toRows)
private def box28716_6_gram2_left : Option (Grid 12) := box28716_6_gram2_leftRows.map Grid.ofRows
private theorem box28716_6_gram2_left_eq : splitChild? row28716Orientation.signs box28716_6_gram2_run0 0 0 3 4 (117605883608446) false = box28716_6_gram2_left := by decide +kernel

private def box28716_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram2_run0 0 0 3 4 (117605883608446) true).map Grid.toRows)
private def box28716_6_gram2_right : Option (Grid 12) := box28716_6_gram2_rightRows.map Grid.ofRows
private theorem box28716_6_gram2_right_eq : splitChild? row28716Orientation.signs box28716_6_gram2_run0 0 0 3 4 (117605883608446) true = box28716_6_gram2_right := by decide +kernel

private def box28716_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram2_left.bind (run row28716Orientation.signs 32 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5b3a5b1a571b485a354a391a381a3b983a583ba53a853a143534185ba53bab9a8b198a1b5b3a543a5b1a5a5b3b9a354a381a3ba53a853a143534143a554a35431))).map Grid.toRows)
private def box28716_6_gram3_run0 : Option (Grid 12) := box28716_6_gram3_run0Rows.map Grid.ofRows
private theorem box28716_6_gram3_run0_eq : (box28716_6_gram2_left.bind (run row28716Orientation.signs 32 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5b3a5b1a571b485a354a391a381a3b983a583ba53a853a143534185ba53bab9a8b198a1b5b3a543a5b1a5a5b3b9a354a381a3ba53a853a143534143a554a35431)) = box28716_6_gram3_run0 := by decide +kernel

private def box28716_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram3_run0.bind (run row28716Orientation.signs 32 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5))).map Grid.toRows)
private def box28716_6_gram3_run32 : Option (Grid 12) := box28716_6_gram3_run32Rows.map Grid.ofRows
private theorem box28716_6_gram3_run32_eq : (box28716_6_gram3_run0.bind (run row28716Orientation.signs 32 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5)) = box28716_6_gram3_run32 := by decide +kernel

private def box28716_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram3_run32.bind (run row28716Orientation.signs 8 0x32ba3298b28792a6a296b3a5a2b3ba53))).map Grid.toRows)
private def box28716_6_gram3_run64 : Option (Grid 12) := box28716_6_gram3_run64Rows.map Grid.ofRows
private theorem box28716_6_gram3_run64_eq : (box28716_6_gram3_run32.bind (run row28716Orientation.signs 8 0x32ba3298b28792a6a296b3a5a2b3ba53)) = box28716_6_gram3_run64 := by decide +kernel

private theorem box28716_6_gram3_run : box28716_6_gram2_left.bind (run row28716Orientation.signs 72 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5b3a5b1a571b485a354a391a381a3b983a583ba53a853a143534185ba53bab9a8b198a1b5b3a543a5b1a5a5b3b9a354a381a3ba53a853a143534143a554a35431) = box28716_6_gram3_run64 :=
  run_from_eq row28716Orientation.signs 32 40 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5b3a5b1a571b485a354a391a381a3b983a583ba53a853a143534185ba53bab9a8b198a1b5b3a543a5b1a5a5b3b9a354a381a3ba53a853a143534143a554a35431 box28716_6_gram3_run0_eq (run_from_eq row28716Orientation.signs 32 8 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5 box28716_6_gram3_run32_eq (box28716_6_gram3_run64_eq))

def box28716_6_gram3 : Tree 12 := .close 72 0x32ba3298b28792a6a296b3a5a2b3ba538291927182715341a2312190321097b853a82197b287b3a571b454a391a381a3b983a583a853907282917091827153419721219085ba97b853a8b1982197a1b5b3a5b1a571b485a354a391a381a3b983a583ba53a853a143534185ba53bab9a8b198a1b5b3a543a5b1a5a5b3b9a354a381a3ba53a853a143534143a554a35431
private theorem box28716_6_gram3_checked : box28716_6_gram3.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box28716_6_gram3_run (by decide +kernel)

private def box28716_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram2_right.bind (run row28716Orientation.signs 7 0xa2b34231b28743b2829142313210))).map Grid.toRows)
private def box28716_6_gram4_run0 : Option (Grid 12) := box28716_6_gram4_run0Rows.map Grid.ofRows
private theorem box28716_6_gram4_run0_eq : (box28716_6_gram2_right.bind (run row28716Orientation.signs 7 0xa2b34231b28743b2829142313210)) = box28716_6_gram4_run0 := by decide +kernel

private theorem box28716_6_gram4_run : box28716_6_gram2_right.bind (run row28716Orientation.signs 7 0xa2b34231b28743b2829142313210) = box28716_6_gram4_run0 :=
  box28716_6_gram4_run0_eq

private def box28716_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram4_run0 0 0 4 8 (-64122494542533) false).map Grid.toRows)
private def box28716_6_gram4_left : Option (Grid 12) := box28716_6_gram4_leftRows.map Grid.ofRows
private theorem box28716_6_gram4_left_eq : splitChild? row28716Orientation.signs box28716_6_gram4_run0 0 0 4 8 (-64122494542533) false = box28716_6_gram4_left := by decide +kernel

private def box28716_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram4_run0 0 0 4 8 (-64122494542533) true).map Grid.toRows)
private def box28716_6_gram4_right : Option (Grid 12) := box28716_6_gram4_rightRows.map Grid.ofRows
private theorem box28716_6_gram4_right_eq : splitChild? row28716Orientation.signs box28716_6_gram4_run0 0 0 4 8 (-64122494542533) true = box28716_6_gram4_right := by decide +kernel

private def box28716_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram4_left.bind (run row28716Orientation.signs 6 0x409194a0409194a343a84287))).map Grid.toRows)
private def box28716_6_gram5_run0 : Option (Grid 12) := box28716_6_gram5_run0Rows.map Grid.ofRows
private theorem box28716_6_gram5_run0_eq : (box28716_6_gram4_left.bind (run row28716Orientation.signs 6 0x409194a0409194a343a84287)) = box28716_6_gram5_run0 := by decide +kernel

private theorem box28716_6_gram5_run : box28716_6_gram4_left.bind (run row28716Orientation.signs 6 0x409194a0409194a343a84287) = box28716_6_gram5_run0 :=
  box28716_6_gram5_run0_eq

private def box28716_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram5_run0 0 0 3 4 (143819678185027) false).map Grid.toRows)
private def box28716_6_gram5_left : Option (Grid 12) := box28716_6_gram5_leftRows.map Grid.ofRows
private theorem box28716_6_gram5_left_eq : splitChild? row28716Orientation.signs box28716_6_gram5_run0 0 0 3 4 (143819678185027) false = box28716_6_gram5_left := by decide +kernel

private def box28716_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_6_gram5_run0 0 0 3 4 (143819678185027) true).map Grid.toRows)
private def box28716_6_gram5_right : Option (Grid 12) := box28716_6_gram5_rightRows.map Grid.ofRows
private theorem box28716_6_gram5_right_eq : splitChild? row28716Orientation.signs box28716_6_gram5_run0 0 0 3 4 (143819678185027) true = box28716_6_gram5_right := by decide +kernel

private def box28716_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram5_left.bind (run row28716Orientation.signs 32 0x32bab3983298b987b28792a6a29682748472b9328291978192718271423197212190a2402197428792a671b4908382914231803197212190a2403240b198219771b4b1a391a381a3a143a043423140313240))).map Grid.toRows)
private def box28716_6_gram6_run0 : Option (Grid 12) := box28716_6_gram6_run0Rows.map Grid.ofRows
private theorem box28716_6_gram6_run0_eq : (box28716_6_gram5_left.bind (run row28716Orientation.signs 32 0x32bab3983298b987b28792a6a29682748472b9328291978192718271423197212190a2402197428792a671b4908382914231803197212190a2403240b198219771b4b1a391a381a3a143a043423140313240)) = box28716_6_gram6_run0 := by decide +kernel

private def box28716_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram6_run0.bind (run row28716Orientation.signs 9 0x32bab3983298b987b28792a6a29682748472))).map Grid.toRows)
private def box28716_6_gram6_run32 : Option (Grid 12) := box28716_6_gram6_run32Rows.map Grid.ofRows
private theorem box28716_6_gram6_run32_eq : (box28716_6_gram6_run0.bind (run row28716Orientation.signs 9 0x32bab3983298b987b28792a6a29682748472)) = box28716_6_gram6_run32 := by decide +kernel

private theorem box28716_6_gram6_run : box28716_6_gram5_left.bind (run row28716Orientation.signs 41 0x32bab3983298b987b28792a6a29682748472b9328291978192718271423197212190a2402197428792a671b4908382914231803197212190a2403240b198219771b4b1a391a381a3a143a043423140313240) = box28716_6_gram6_run32 :=
  run_from_eq row28716Orientation.signs 32 9 0x32bab3983298b987b28792a6a29682748472b9328291978192718271423197212190a2402197428792a671b4908382914231803197212190a2403240b198219771b4b1a391a381a3a143a043423140313240 box28716_6_gram6_run0_eq (box28716_6_gram6_run32_eq)

def box28716_6_gram6 : Tree 12 := .close 41 0x32bab3983298b987b28792a6a29682748472b9328291978192718271423197212190a2402197428792a671b4908382914231803197212190a2403240b198219771b4b1a391a381a3a143a043423140313240
private theorem box28716_6_gram6_checked : box28716_6_gram6.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box28716_6_gram6_run (by decide +kernel)

private def box28716_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram5_right.bind (run row28716Orientation.signs 1 0x8043))).map Grid.toRows)
private def box28716_6_gram7_run0 : Option (Grid 12) := box28716_6_gram7_run0Rows.map Grid.ofRows
private theorem box28716_6_gram7_run0_eq : (box28716_6_gram5_right.bind (run row28716Orientation.signs 1 0x8043)) = box28716_6_gram7_run0 := by decide +kernel

private theorem box28716_6_gram7_run : box28716_6_gram5_right.bind (run row28716Orientation.signs 1 0x8043) = box28716_6_gram7_run0 :=
  box28716_6_gram7_run0_eq

def box28716_6_gram7 : Tree 12 := .close 1 0x8043
private theorem box28716_6_gram7_checked : box28716_6_gram7.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box28716_6_gram7_run (by decide +kernel)

def box28716_6_gram5 : Tree 12 := .split 6 0x409194a0409194a343a84287 3 4 (143819678185027) box28716_6_gram6 box28716_6_gram7
private theorem box28716_6_gram5_checked : box28716_6_gram5.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box28716_6_gram5_run box28716_6_gram5_left_eq box28716_6_gram5_right_eq box28716_6_gram6_checked box28716_6_gram7_checked

private def box28716_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_6_gram4_right.bind (run row28716Orientation.signs 1 0xb784))).map Grid.toRows)
private def box28716_6_gram8_run0 : Option (Grid 12) := box28716_6_gram8_run0Rows.map Grid.ofRows
private theorem box28716_6_gram8_run0_eq : (box28716_6_gram4_right.bind (run row28716Orientation.signs 1 0xb784)) = box28716_6_gram8_run0 := by decide +kernel

private theorem box28716_6_gram8_run : box28716_6_gram4_right.bind (run row28716Orientation.signs 1 0xb784) = box28716_6_gram8_run0 :=
  box28716_6_gram8_run0_eq

def box28716_6_gram8 : Tree 12 := .close 1 0xb784
private theorem box28716_6_gram8_checked : box28716_6_gram8.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box28716_6_gram8_run (by decide +kernel)

def box28716_6_gram4 : Tree 12 := .split 7 0xa2b34231b28743b2829142313210 4 8 (-64122494542533) box28716_6_gram5 box28716_6_gram8
private theorem box28716_6_gram4_checked : box28716_6_gram4.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box28716_6_gram4_run box28716_6_gram4_left_eq box28716_6_gram4_right_eq box28716_6_gram5_checked box28716_6_gram8_checked

def box28716_6_gram2 : Tree 12 := .split 18 0x2197b287a1b58291b19891a3a1b582712190b19891a3a1b5b19891a3a1b571b4b784b198 3 4 (117605883608446) box28716_6_gram3 box28716_6_gram4
private theorem box28716_6_gram2_checked : box28716_6_gram2.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box28716_6_gram2_run box28716_6_gram2_left_eq box28716_6_gram2_right_eq box28716_6_gram3_checked box28716_6_gram4_checked

def box28716_6_gram0 : Tree 12 := .split 22 0xb9a891a3a983a85385ba53baa1b5ba53a85385ba53bab198a5b3b9a391a3ba53a853a15385bab3a5b1a5a5b3 4 8 (-97622955325452) box28716_6_gram1 box28716_6_gram2
private theorem box28716_6_gram0_checked : box28716_6_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_6_start = true :=
  Tree.checkToFrom_split_eq box28716_6_gram0_run box28716_6_gram0_left_eq box28716_6_gram0_right_eq box28716_6_gram1_checked box28716_6_gram2_checked

def box28716_6 : CoherenceTree 12 := .box box28716_6_gram0

theorem box28716_6_checked : box28716_6.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box28716_6_gram0)
    box28716_6_start_eq box28716_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
