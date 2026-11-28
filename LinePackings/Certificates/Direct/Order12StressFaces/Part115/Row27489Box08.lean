module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27489_8_start : Option (Grid 12) := box27489_8_startRows.map Grid.ofRows
private theorem box27489_8_start_eq : (some (angleStart row27489Pattern row27489Cuts (206743370393976, 207112806300908))) = box27489_8_start := by decide +kernel

private theorem box27489_8_gram0_run : box27489_8_start.bind (run row27489Orientation.signs 0 0x0) = box27489_8_start :=
  run_from_zero row27489Orientation.signs 0 box27489_8_start

private def box27489_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_start 0 0 1 7 (-116355927454512) false).map Grid.toRows)
private def box27489_8_gram0_left : Option (Grid 12) := box27489_8_gram0_leftRows.map Grid.ofRows
private theorem box27489_8_gram0_left_eq : splitChild? row27489Orientation.signs box27489_8_start 0 0 1 7 (-116355927454512) false = box27489_8_gram0_left := by decide +kernel

private def box27489_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_start 0 0 1 7 (-116355927454512) true).map Grid.toRows)
private def box27489_8_gram0_right : Option (Grid 12) := box27489_8_gram0_rightRows.map Grid.ofRows
private theorem box27489_8_gram0_right_eq : splitChild? row27489Orientation.signs box27489_8_start 0 0 1 7 (-116355927454512) true = box27489_8_gram0_right := by decide +kernel

private def box27489_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621))).map Grid.toRows)
private def box27489_8_gram1_run0 : Option (Grid 12) := box27489_8_gram1_run0Rows.map Grid.ofRows
private theorem box27489_8_gram1_run0_eq : (box27489_8_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621)) = box27489_8_gram1_run0 := by decide +kernel

private theorem box27489_8_gram1_run : box27489_8_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621) = box27489_8_gram1_run0 :=
  box27489_8_gram1_run0_eq

private def box27489_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram1_run0 0 0 0 7 (80065622958750) false).map Grid.toRows)
private def box27489_8_gram1_left : Option (Grid 12) := box27489_8_gram1_leftRows.map Grid.ofRows
private theorem box27489_8_gram1_left_eq : splitChild? row27489Orientation.signs box27489_8_gram1_run0 0 0 0 7 (80065622958750) false = box27489_8_gram1_left := by decide +kernel

private def box27489_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram1_run0 0 0 0 7 (80065622958750) true).map Grid.toRows)
private def box27489_8_gram1_right : Option (Grid 12) := box27489_8_gram1_rightRows.map Grid.ofRows
private theorem box27489_8_gram1_right_eq : splitChild? row27489Orientation.signs box27489_8_gram1_run0 0 0 0 7 (80065622958750) true = box27489_8_gram1_right := by decide +kernel

private def box27489_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram1_left.bind (run row27489Orientation.signs 16 0x3210213032102130321021303210954150212130a17591735471327071307310))).map Grid.toRows)
private def box27489_8_gram2_run0 : Option (Grid 12) := box27489_8_gram2_run0Rows.map Grid.ofRows
private theorem box27489_8_gram2_run0_eq : (box27489_8_gram1_left.bind (run row27489Orientation.signs 16 0x3210213032102130321021303210954150212130a17591735471327071307310)) = box27489_8_gram2_run0 := by decide +kernel

private theorem box27489_8_gram2_run : box27489_8_gram1_left.bind (run row27489Orientation.signs 16 0x3210213032102130321021303210954150212130a17591735471327071307310) = box27489_8_gram2_run0 :=
  box27489_8_gram2_run0_eq

private def box27489_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram2_run0 0 0 0 7 (51148328678421) false).map Grid.toRows)
private def box27489_8_gram2_left : Option (Grid 12) := box27489_8_gram2_leftRows.map Grid.ofRows
private theorem box27489_8_gram2_left_eq : splitChild? row27489Orientation.signs box27489_8_gram2_run0 0 0 0 7 (51148328678421) false = box27489_8_gram2_left := by decide +kernel

private def box27489_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram2_run0 0 0 0 7 (51148328678421) true).map Grid.toRows)
private def box27489_8_gram2_right : Option (Grid 12) := box27489_8_gram2_rightRows.map Grid.ofRows
private theorem box27489_8_gram2_right_eq : splitChild? row27489Orientation.signs box27489_8_gram2_run0 0 0 0 7 (51148328678421) true = box27489_8_gram2_right := by decide +kernel

private def box27489_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram2_left.bind (run row27489Orientation.signs 32 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a2814251963192314231403163215321502196705470437073502130732063203210507353216021502121309173954154709270327097407320))).map Grid.toRows)
private def box27489_8_gram3_run0 : Option (Grid 12) := box27489_8_gram3_run0Rows.map Grid.ofRows
private theorem box27489_8_gram3_run0_eq : (box27489_8_gram2_left.bind (run row27489Orientation.signs 32 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a2814251963192314231403163215321502196705470437073502130732063203210507353216021502121309173954154709270327097407320)) = box27489_8_gram3_run0 := by decide +kernel

private def box27489_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram3_run0.bind (run row27489Orientation.signs 32 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573))).map Grid.toRows)
private def box27489_8_gram3_run32 : Option (Grid 12) := box27489_8_gram3_run32Rows.map Grid.ofRows
private theorem box27489_8_gram3_run32_eq : (box27489_8_gram3_run0.bind (run row27489Orientation.signs 32 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573)) = box27489_8_gram3_run32 := by decide +kernel

private def box27489_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram3_run32.bind (run row27489Orientation.signs 19 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9))).map Grid.toRows)
private def box27489_8_gram3_run64 : Option (Grid 12) := box27489_8_gram3_run64Rows.map Grid.ofRows
private theorem box27489_8_gram3_run64_eq : (box27489_8_gram3_run32.bind (run row27489Orientation.signs 19 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9)) = box27489_8_gram3_run64 := by decide +kernel

private theorem box27489_8_gram3_run : box27489_8_gram2_left.bind (run row27489Orientation.signs 83 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a2814251963192314231403163215321502196705470437073502130732063203210507353216021502121309173954154709270327097407320) = box27489_8_gram3_run64 :=
  run_from_eq row27489Orientation.signs 32 51 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a2814251963192314231403163215321502196705470437073502130732063203210507353216021502121309173954154709270327097407320 box27489_8_gram3_run0_eq (run_from_eq row27489Orientation.signs 32 19 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573 box27489_8_gram3_run32_eq (box27489_8_gram3_run64_eq))

def box27489_8_gram3 : Tree 12 := .close 83 0x716476936193965395a29162965276329132a26165216321532195707350974021303210a6b9a9b66395617492647693957392735273907396537653a9529152425142314031a621652163215321502195705470437073509740213032104375639492649573927352739073a2814251963192314231403163215321502196705470437073502130732063203210507353216021502121309173954154709270327097407320
private theorem box27489_8_gram3_checked : box27489_8_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_8_gram3_run (by decide +kernel)

private def box27489_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram2_right.bind (run row27489Orientation.signs 12 0x967076203210609450219670213095736072327071307310))).map Grid.toRows)
private def box27489_8_gram4_run0 : Option (Grid 12) := box27489_8_gram4_run0Rows.map Grid.ofRows
private theorem box27489_8_gram4_run0_eq : (box27489_8_gram2_right.bind (run row27489Orientation.signs 12 0x967076203210609450219670213095736072327071307310)) = box27489_8_gram4_run0 := by decide +kernel

private theorem box27489_8_gram4_run : box27489_8_gram2_right.bind (run row27489Orientation.signs 12 0x967076203210609450219670213095736072327071307310) = box27489_8_gram4_run0 :=
  box27489_8_gram4_run0_eq

private def box27489_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram4_run0 0 0 1 7 (-132866736799083) false).map Grid.toRows)
private def box27489_8_gram4_left : Option (Grid 12) := box27489_8_gram4_leftRows.map Grid.ofRows
private theorem box27489_8_gram4_left_eq : splitChild? row27489Orientation.signs box27489_8_gram4_run0 0 0 1 7 (-132866736799083) false = box27489_8_gram4_left := by decide +kernel

private def box27489_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram4_run0 0 0 1 7 (-132866736799083) true).map Grid.toRows)
private def box27489_8_gram4_right : Option (Grid 12) := box27489_8_gram4_rightRows.map Grid.ofRows
private theorem box27489_8_gram4_right_eq : splitChild? row27489Orientation.signs box27489_8_gram4_run0 0 0 1 7 (-132866736799083) true = box27489_8_gram4_right := by decide +kernel

private def box27489_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram4_left.bind (run row27489Orientation.signs 32 0x40a9a097a9b69764a681a971a071a061a751a4514031a621862196709170435021307620a287a475a175609461749764907386726072a7815471437182713271a75176217310))).map Grid.toRows)
private def box27489_8_gram5_run0 : Option (Grid 12) := box27489_8_gram5_run0Rows.map Grid.ofRows
private theorem box27489_8_gram5_run0_eq : (box27489_8_gram4_left.bind (run row27489Orientation.signs 32 0x40a9a097a9b69764a681a971a071a061a751a4514031a621862196709170435021307620a287a475a175609461749764907386726072a7815471437182713271a75176217310)) = box27489_8_gram5_run0 := by decide +kernel

private def box27489_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram5_run0.bind (run row27489Orientation.signs 3 0x40a9a097a9b6))).map Grid.toRows)
private def box27489_8_gram5_run32 : Option (Grid 12) := box27489_8_gram5_run32Rows.map Grid.ofRows
private theorem box27489_8_gram5_run32_eq : (box27489_8_gram5_run0.bind (run row27489Orientation.signs 3 0x40a9a097a9b6)) = box27489_8_gram5_run32 := by decide +kernel

private theorem box27489_8_gram5_run : box27489_8_gram4_left.bind (run row27489Orientation.signs 35 0x40a9a097a9b69764a681a971a071a061a751a4514031a621862196709170435021307620a287a475a175609461749764907386726072a7815471437182713271a75176217310) = box27489_8_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 3 0x40a9a097a9b69764a681a971a071a061a751a4514031a621862196709170435021307620a287a475a175609461749764907386726072a7815471437182713271a75176217310 box27489_8_gram5_run0_eq (box27489_8_gram5_run32_eq)

def box27489_8_gram5 : Tree 12 := .close 35 0x40a9a097a9b69764a681a971a071a061a751a4514031a621862196709170435021307620a287a475a175609461749764907386726072a7815471437182713271a75176217310
private theorem box27489_8_gram5_checked : box27489_8_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_8_gram5_run (by decide +kernel)

private def box27489_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram4_right.bind (run row27489Orientation.signs 11 0x92539264534196704350954042767620609454714371))).map Grid.toRows)
private def box27489_8_gram6_run0 : Option (Grid 12) := box27489_8_gram6_run0Rows.map Grid.ofRows
private theorem box27489_8_gram6_run0_eq : (box27489_8_gram4_right.bind (run row27489Orientation.signs 11 0x92539264534196704350954042767620609454714371)) = box27489_8_gram6_run0 := by decide +kernel

private theorem box27489_8_gram6_run : box27489_8_gram4_right.bind (run row27489Orientation.signs 11 0x92539264534196704350954042767620609454714371) = box27489_8_gram6_run0 :=
  box27489_8_gram6_run0_eq

private def box27489_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram6_run0 0 0 0 7 (65606975818585) false).map Grid.toRows)
private def box27489_8_gram6_left : Option (Grid 12) := box27489_8_gram6_leftRows.map Grid.ofRows
private theorem box27489_8_gram6_left_eq : splitChild? row27489Orientation.signs box27489_8_gram6_run0 0 0 0 7 (65606975818585) false = box27489_8_gram6_left := by decide +kernel

private def box27489_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram6_run0 0 0 0 7 (65606975818585) true).map Grid.toRows)
private def box27489_8_gram6_right : Option (Grid 12) := box27489_8_gram6_rightRows.map Grid.ofRows
private theorem box27489_8_gram6_right_eq : splitChild? row27489Orientation.signs box27489_8_gram6_run0 0 0 0 7 (65606975818585) true = box27489_8_gram6_right := by decide +kernel

private def box27489_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram6_left.bind (run row27489Orientation.signs 32 0x319291329231913032109176917592649073907296709270427021307620321060946174976492644031967042704350954021307620321060944271425140316021502143502130507332707310))).map Grid.toRows)
private def box27489_8_gram7_run0 : Option (Grid 12) := box27489_8_gram7_run0Rows.map Grid.ofRows
private theorem box27489_8_gram7_run0_eq : (box27489_8_gram6_left.bind (run row27489Orientation.signs 32 0x319291329231913032109176917592649073907296709270427021307620321060946174976492644031967042704350954021307620321060944271425140316021502143502130507332707310)) = box27489_8_gram7_run0 := by decide +kernel

private def box27489_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram7_run0.bind (run row27489Orientation.signs 7 0x3192913292319130321091769175))).map Grid.toRows)
private def box27489_8_gram7_run32 : Option (Grid 12) := box27489_8_gram7_run32Rows.map Grid.ofRows
private theorem box27489_8_gram7_run32_eq : (box27489_8_gram7_run0.bind (run row27489Orientation.signs 7 0x3192913292319130321091769175)) = box27489_8_gram7_run32 := by decide +kernel

private theorem box27489_8_gram7_run : box27489_8_gram6_left.bind (run row27489Orientation.signs 39 0x319291329231913032109176917592649073907296709270427021307620321060946174976492644031967042704350954021307620321060944271425140316021502143502130507332707310) = box27489_8_gram7_run32 :=
  run_from_eq row27489Orientation.signs 32 7 0x319291329231913032109176917592649073907296709270427021307620321060946174976492644031967042704350954021307620321060944271425140316021502143502130507332707310 box27489_8_gram7_run0_eq (box27489_8_gram7_run32_eq)

def box27489_8_gram7 : Tree 12 := .close 39 0x319291329231913032109176917592649073907296709270427021307620321060946174976492644031967042704350954021307620321060944271425140316021502143502130507332707310
private theorem box27489_8_gram7_checked : box27489_8_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_8_gram7_run (by decide +kernel)

private def box27489_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram6_right.bind (run row27489Orientation.signs 9 0x709660949764907360729670764076207310))).map Grid.toRows)
private def box27489_8_gram8_run0 : Option (Grid 12) := box27489_8_gram8_run0Rows.map Grid.ofRows
private theorem box27489_8_gram8_run0_eq : (box27489_8_gram6_right.bind (run row27489Orientation.signs 9 0x709660949764907360729670764076207310)) = box27489_8_gram8_run0 := by decide +kernel

private theorem box27489_8_gram8_run : box27489_8_gram6_right.bind (run row27489Orientation.signs 9 0x709660949764907360729670764076207310) = box27489_8_gram8_run0 :=
  box27489_8_gram8_run0_eq

def box27489_8_gram8 : Tree 12 := .close 9 0x709660949764907360729670764076207310
private theorem box27489_8_gram8_checked : box27489_8_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_8_gram8_run (by decide +kernel)

def box27489_8_gram6 : Tree 12 := .split 11 0x92539264534196704350954042767620609454714371 0 7 (65606975818585) box27489_8_gram7 box27489_8_gram8
private theorem box27489_8_gram6_checked : box27489_8_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_8_gram6_run box27489_8_gram6_left_eq box27489_8_gram6_right_eq box27489_8_gram7_checked box27489_8_gram8_checked

def box27489_8_gram4 : Tree 12 := .split 12 0x967076203210609450219670213095736072327071307310 1 7 (-132866736799083) box27489_8_gram5 box27489_8_gram6
private theorem box27489_8_gram4_checked : box27489_8_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_8_gram4_run box27489_8_gram4_left_eq box27489_8_gram4_right_eq box27489_8_gram5_checked box27489_8_gram6_checked

def box27489_8_gram2 : Tree 12 := .split 16 0x3210213032102130321021303210954150212130a17591735471327071307310 0 7 (51148328678421) box27489_8_gram3 box27489_8_gram4
private theorem box27489_8_gram2_checked : box27489_8_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_8_gram2_run box27489_8_gram2_left_eq box27489_8_gram2_right_eq box27489_8_gram3_checked box27489_8_gram4_checked

private def box27489_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310))).map Grid.toRows)
private def box27489_8_gram9_run0 : Option (Grid 12) := box27489_8_gram9_run0Rows.map Grid.ofRows
private theorem box27489_8_gram9_run0_eq : (box27489_8_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310)) = box27489_8_gram9_run0 := by decide +kernel

private theorem box27489_8_gram9_run : box27489_8_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310) = box27489_8_gram9_run0 :=
  box27489_8_gram9_run0_eq

def box27489_8_gram9 : Tree 12 := .close 10 0x9064907360727690967073106072703171307310
private theorem box27489_8_gram9_checked : box27489_8_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_8_gram9_run (by decide +kernel)

def box27489_8_gram1 : Tree 12 := .split 5 0xa287a781827170417621 0 7 (80065622958750) box27489_8_gram2 box27489_8_gram9
private theorem box27489_8_gram1_checked : box27489_8_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_8_gram1_run box27489_8_gram1_left_eq box27489_8_gram1_right_eq box27489_8_gram2_checked box27489_8_gram9_checked

private def box27489_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_8_gram10_run0 : Option (Grid 12) := box27489_8_gram10_run0Rows.map Grid.ofRows
private theorem box27489_8_gram10_run0_eq : (box27489_8_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_8_gram10_run0 := by decide +kernel

private theorem box27489_8_gram10_run : box27489_8_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_8_gram10_run0 :=
  box27489_8_gram10_run0_eq

private def box27489_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram10_run0 0 0 0 7 (103821683281858) false).map Grid.toRows)
private def box27489_8_gram10_left : Option (Grid 12) := box27489_8_gram10_leftRows.map Grid.ofRows
private theorem box27489_8_gram10_left_eq : splitChild? row27489Orientation.signs box27489_8_gram10_run0 0 0 0 7 (103821683281858) false = box27489_8_gram10_left := by decide +kernel

private def box27489_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram10_run0 0 0 0 7 (103821683281858) true).map Grid.toRows)
private def box27489_8_gram10_right : Option (Grid 12) := box27489_8_gram10_rightRows.map Grid.ofRows
private theorem box27489_8_gram10_right_eq : splitChild? row27489Orientation.signs box27489_8_gram10_run0 0 0 0 7 (103821683281858) true = box27489_8_gram10_right := by decide +kernel

private theorem box27489_8_gram11_run : box27489_8_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_8_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_8_gram10_left

private def box27489_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram10_left 0 0 1 7 (-71455083526217) false).map Grid.toRows)
private def box27489_8_gram11_left : Option (Grid 12) := box27489_8_gram11_leftRows.map Grid.ofRows
private theorem box27489_8_gram11_left_eq : splitChild? row27489Orientation.signs box27489_8_gram10_left 0 0 1 7 (-71455083526217) false = box27489_8_gram11_left := by decide +kernel

private def box27489_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram10_left 0 0 1 7 (-71455083526217) true).map Grid.toRows)
private def box27489_8_gram11_right : Option (Grid 12) := box27489_8_gram11_rightRows.map Grid.ofRows
private theorem box27489_8_gram11_right_eq : splitChild? row27489Orientation.signs box27489_8_gram10_left 0 0 1 7 (-71455083526217) true = box27489_8_gram11_right := by decide +kernel

private theorem box27489_8_gram12_run : box27489_8_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_8_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_8_gram11_left

private def box27489_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram11_left 0 0 0 7 (63026358839975) false).map Grid.toRows)
private def box27489_8_gram12_left : Option (Grid 12) := box27489_8_gram12_leftRows.map Grid.ofRows
private theorem box27489_8_gram12_left_eq : splitChild? row27489Orientation.signs box27489_8_gram11_left 0 0 0 7 (63026358839975) false = box27489_8_gram12_left := by decide +kernel

private def box27489_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram11_left 0 0 0 7 (63026358839975) true).map Grid.toRows)
private def box27489_8_gram12_right : Option (Grid 12) := box27489_8_gram12_rightRows.map Grid.ofRows
private theorem box27489_8_gram12_right_eq : splitChild? row27489Orientation.signs box27489_8_gram11_left 0 0 0 7 (63026358839975) true = box27489_8_gram12_right := by decide +kernel

private def box27489_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram12_left.bind (run row27489Orientation.signs 20 0x32702130731032105073706276215321602121307320321042512130321054712130321032707310))).map Grid.toRows)
private def box27489_8_gram13_run0 : Option (Grid 12) := box27489_8_gram13_run0Rows.map Grid.ofRows
private theorem box27489_8_gram13_run0_eq : (box27489_8_gram12_left.bind (run row27489Orientation.signs 20 0x32702130731032105073706276215321602121307320321042512130321054712130321032707310)) = box27489_8_gram13_run0 := by decide +kernel

private theorem box27489_8_gram13_run : box27489_8_gram12_left.bind (run row27489Orientation.signs 20 0x32702130731032105073706276215321602121307320321042512130321054712130321032707310) = box27489_8_gram13_run0 :=
  box27489_8_gram13_run0_eq

private def box27489_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram13_run0 0 0 0 7 (43552059651621) false).map Grid.toRows)
private def box27489_8_gram13_left : Option (Grid 12) := box27489_8_gram13_leftRows.map Grid.ofRows
private theorem box27489_8_gram13_left_eq : splitChild? row27489Orientation.signs box27489_8_gram13_run0 0 0 0 7 (43552059651621) false = box27489_8_gram13_left := by decide +kernel

private def box27489_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram13_run0 0 0 0 7 (43552059651621) true).map Grid.toRows)
private def box27489_8_gram13_right : Option (Grid 12) := box27489_8_gram13_rightRows.map Grid.ofRows
private theorem box27489_8_gram13_right_eq : splitChild? row27489Orientation.signs box27489_8_gram13_run0 0 0 0 7 (43552059651621) true = box27489_8_gram13_right := by decide +kernel

private def box27489_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_8_gram14_run0 : Option (Grid 12) := box27489_8_gram14_run0Rows.map Grid.ofRows
private theorem box27489_8_gram14_run0_eq : (box27489_8_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_8_gram14_run0 := by decide +kernel

private theorem box27489_8_gram14_run : box27489_8_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_8_gram14_run0 :=
  box27489_8_gram14_run0_eq

def box27489_8_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_8_gram14_checked : box27489_8_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_8_gram14_run (by decide +kernel)

private def box27489_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram13_right.bind (run row27489Orientation.signs 32 0x91323261923191302130632061203210639560946174926490649532427142514051954192317621652163216021954071302130732053105210321061749264547142715071954176215021967042703270917071302130732073103210))).map Grid.toRows)
private def box27489_8_gram15_run0 : Option (Grid 12) := box27489_8_gram15_run0Rows.map Grid.ofRows
private theorem box27489_8_gram15_run0_eq : (box27489_8_gram13_right.bind (run row27489Orientation.signs 32 0x91323261923191302130632061203210639560946174926490649532427142514051954192317621652163216021954071302130732053105210321061749264547142715071954176215021967042703270917071302130732073103210)) = box27489_8_gram15_run0 := by decide +kernel

private def box27489_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram15_run0.bind (run row27489Orientation.signs 15 0x913232619231913021306320612032106395609461749264906495324271))).map Grid.toRows)
private def box27489_8_gram15_run32 : Option (Grid 12) := box27489_8_gram15_run32Rows.map Grid.ofRows
private theorem box27489_8_gram15_run32_eq : (box27489_8_gram15_run0.bind (run row27489Orientation.signs 15 0x913232619231913021306320612032106395609461749264906495324271)) = box27489_8_gram15_run32 := by decide +kernel

private theorem box27489_8_gram15_run : box27489_8_gram13_right.bind (run row27489Orientation.signs 47 0x91323261923191302130632061203210639560946174926490649532427142514051954192317621652163216021954071302130732053105210321061749264547142715071954176215021967042703270917071302130732073103210) = box27489_8_gram15_run32 :=
  run_from_eq row27489Orientation.signs 32 15 0x91323261923191302130632061203210639560946174926490649532427142514051954192317621652163216021954071302130732053105210321061749264547142715071954176215021967042703270917071302130732073103210 box27489_8_gram15_run0_eq (box27489_8_gram15_run32_eq)

def box27489_8_gram15 : Tree 12 := .close 47 0x91323261923191302130632061203210639560946174926490649532427142514051954192317621652163216021954071302130732053105210321061749264547142715071954176215021967042703270917071302130732073103210
private theorem box27489_8_gram15_checked : box27489_8_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_8_gram15_run (by decide +kernel)

def box27489_8_gram13 : Tree 12 := .split 20 0x32702130731032105073706276215321602121307320321042512130321054712130321032707310 0 7 (43552059651621) box27489_8_gram14 box27489_8_gram15
private theorem box27489_8_gram13_checked : box27489_8_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_8_gram13_run box27489_8_gram13_left_eq box27489_8_gram13_right_eq box27489_8_gram14_checked box27489_8_gram15_checked

private theorem box27489_8_gram16_run : box27489_8_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_8_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_8_gram12_right

private def box27489_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram12_right 0 0 1 7 (-93905505490365) false).map Grid.toRows)
private def box27489_8_gram16_left : Option (Grid 12) := box27489_8_gram16_leftRows.map Grid.ofRows
private theorem box27489_8_gram16_left_eq : splitChild? row27489Orientation.signs box27489_8_gram12_right 0 0 1 7 (-93905505490365) false = box27489_8_gram16_left := by decide +kernel

private def box27489_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_8_gram12_right 0 0 1 7 (-93905505490365) true).map Grid.toRows)
private def box27489_8_gram16_right : Option (Grid 12) := box27489_8_gram16_rightRows.map Grid.ofRows
private theorem box27489_8_gram16_right_eq : splitChild? row27489Orientation.signs box27489_8_gram12_right 0 0 1 7 (-93905505490365) true = box27489_8_gram16_right := by decide +kernel

private def box27489_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram16_left.bind (run row27489Orientation.signs 30 0x709660727062769096707620976460727062769096707620976460727062967076407620609460729670764076206094967076206094967060727621))).map Grid.toRows)
private def box27489_8_gram17_run0 : Option (Grid 12) := box27489_8_gram17_run0Rows.map Grid.ofRows
private theorem box27489_8_gram17_run0_eq : (box27489_8_gram16_left.bind (run row27489Orientation.signs 30 0x709660727062769096707620976460727062769096707620976460727062967076407620609460729670764076206094967076206094967060727621)) = box27489_8_gram17_run0 := by decide +kernel

private theorem box27489_8_gram17_run : box27489_8_gram16_left.bind (run row27489Orientation.signs 30 0x709660727062769096707620976460727062769096707620976460727062967076407620609460729670764076206094967076206094967060727621) = box27489_8_gram17_run0 :=
  box27489_8_gram17_run0_eq

def box27489_8_gram17 : Tree 12 := .close 30 0x709660727062769096707620976460727062769096707620976460727062967076407620609460729670764076206094967076206094967060727621
private theorem box27489_8_gram17_checked : box27489_8_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27489_8_gram17_run (by decide +kernel)

private def box27489_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram16_right.bind (run row27489Orientation.signs 23 0x97607610709697646072706276909670762097646072706276419670762060946174967076206094607296717641))).map Grid.toRows)
private def box27489_8_gram18_run0 : Option (Grid 12) := box27489_8_gram18_run0Rows.map Grid.ofRows
private theorem box27489_8_gram18_run0_eq : (box27489_8_gram16_right.bind (run row27489Orientation.signs 23 0x97607610709697646072706276909670762097646072706276419670762060946174967076206094607296717641)) = box27489_8_gram18_run0 := by decide +kernel

private theorem box27489_8_gram18_run : box27489_8_gram16_right.bind (run row27489Orientation.signs 23 0x97607610709697646072706276909670762097646072706276419670762060946174967076206094607296717641) = box27489_8_gram18_run0 :=
  box27489_8_gram18_run0_eq

def box27489_8_gram18 : Tree 12 := .close 23 0x97607610709697646072706276909670762097646072706276419670762060946174967076206094607296717641
private theorem box27489_8_gram18_checked : box27489_8_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27489_8_gram18_run (by decide +kernel)

def box27489_8_gram16 : Tree 12 := .split 0 0x0 1 7 (-93905505490365) box27489_8_gram17 box27489_8_gram18
private theorem box27489_8_gram16_checked : box27489_8_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_8_gram16_run box27489_8_gram16_left_eq box27489_8_gram16_right_eq box27489_8_gram17_checked box27489_8_gram18_checked

def box27489_8_gram12 : Tree 12 := .split 0 0x0 0 7 (63026358839975) box27489_8_gram13 box27489_8_gram16
private theorem box27489_8_gram12_checked : box27489_8_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_8_gram12_run box27489_8_gram12_left_eq box27489_8_gram12_right_eq box27489_8_gram13_checked box27489_8_gram16_checked

private def box27489_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram11_right.bind (run row27489Orientation.signs 17 0x76212130321032702150731070625062764150216094657471549671547176419170))).map Grid.toRows)
private def box27489_8_gram19_run0 : Option (Grid 12) := box27489_8_gram19_run0Rows.map Grid.ofRows
private theorem box27489_8_gram19_run0_eq : (box27489_8_gram11_right.bind (run row27489Orientation.signs 17 0x76212130321032702150731070625062764150216094657471549671547176419170)) = box27489_8_gram19_run0 := by decide +kernel

private theorem box27489_8_gram19_run : box27489_8_gram11_right.bind (run row27489Orientation.signs 17 0x76212130321032702150731070625062764150216094657471549671547176419170) = box27489_8_gram19_run0 :=
  box27489_8_gram19_run0_eq

def box27489_8_gram19 : Tree 12 := .close 17 0x76212130321032702150731070625062764150216094657471549671547176419170
private theorem box27489_8_gram19_checked : box27489_8_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_8_gram19_run (by decide +kernel)

def box27489_8_gram11 : Tree 12 := .split 0 0x0 1 7 (-71455083526217) box27489_8_gram12 box27489_8_gram19
private theorem box27489_8_gram11_checked : box27489_8_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_8_gram11_run box27489_8_gram11_left_eq box27489_8_gram11_right_eq box27489_8_gram12_checked box27489_8_gram19_checked

private def box27489_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_8_gram10_right.bind (run row27489Orientation.signs 7 0x9064607276909670607270627640))).map Grid.toRows)
private def box27489_8_gram20_run0 : Option (Grid 12) := box27489_8_gram20_run0Rows.map Grid.ofRows
private theorem box27489_8_gram20_run0_eq : (box27489_8_gram10_right.bind (run row27489Orientation.signs 7 0x9064607276909670607270627640)) = box27489_8_gram20_run0 := by decide +kernel

private theorem box27489_8_gram20_run : box27489_8_gram10_right.bind (run row27489Orientation.signs 7 0x9064607276909670607270627640) = box27489_8_gram20_run0 :=
  box27489_8_gram20_run0_eq

def box27489_8_gram20 : Tree 12 := .close 7 0x9064607276909670607270627640
private theorem box27489_8_gram20_checked : box27489_8_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27489_8_gram20_run (by decide +kernel)

def box27489_8_gram10 : Tree 12 := .split 3 0x609496719174 0 7 (103821683281858) box27489_8_gram11 box27489_8_gram20
private theorem box27489_8_gram10_checked : box27489_8_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_8_gram10_run box27489_8_gram10_left_eq box27489_8_gram10_right_eq box27489_8_gram11_checked box27489_8_gram20_checked

def box27489_8_gram0 : Tree 12 := .split 0 0x0 1 7 (-116355927454512) box27489_8_gram1 box27489_8_gram10
private theorem box27489_8_gram0_checked : box27489_8_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_8_start = true :=
  Tree.checkToFrom_split_eq box27489_8_gram0_run box27489_8_gram0_left_eq box27489_8_gram0_right_eq box27489_8_gram1_checked box27489_8_gram10_checked

def box27489_8 : CoherenceTree 12 := .box box27489_8_gram0

theorem box27489_8_checked : box27489_8.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27489_8_gram0)
    box27489_8_start_eq box27489_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
