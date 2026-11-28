module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27489_15_start : Option (Grid 12) := box27489_15_startRows.map Grid.ofRows
private theorem box27489_15_start_eq : (some (angleStart row27489Pattern row27489Cuts (209329421742506, 209698857649439))) = box27489_15_start := by decide +kernel

private def box27489_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_start.bind (run row27489Orientation.signs 3 0x709471844381))).map Grid.toRows)
private def box27489_15_gram0_run0 : Option (Grid 12) := box27489_15_gram0_run0Rows.map Grid.ofRows
private theorem box27489_15_gram0_run0_eq : (box27489_15_start.bind (run row27489Orientation.signs 3 0x709471844381)) = box27489_15_gram0_run0 := by decide +kernel

private theorem box27489_15_gram0_run : box27489_15_start.bind (run row27489Orientation.signs 3 0x709471844381) = box27489_15_gram0_run0 :=
  box27489_15_gram0_run0_eq

private def box27489_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram0_run0 0 0 1 7 (-113248587677353) false).map Grid.toRows)
private def box27489_15_gram0_left : Option (Grid 12) := box27489_15_gram0_leftRows.map Grid.ofRows
private theorem box27489_15_gram0_left_eq : splitChild? row27489Orientation.signs box27489_15_gram0_run0 0 0 1 7 (-113248587677353) false = box27489_15_gram0_left := by decide +kernel

private def box27489_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram0_run0 0 0 1 7 (-113248587677353) true).map Grid.toRows)
private def box27489_15_gram0_right : Option (Grid 12) := box27489_15_gram0_rightRows.map Grid.ofRows
private theorem box27489_15_gram0_right_eq : splitChild? row27489Orientation.signs box27489_15_gram0_run0 0 0 1 7 (-113248587677353) true = box27489_15_gram0_right := by decide +kernel

private def box27489_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram0_left.bind (run row27489Orientation.signs 10 0x5021321021303210213032102130617432717621))).map Grid.toRows)
private def box27489_15_gram1_run0 : Option (Grid 12) := box27489_15_gram1_run0Rows.map Grid.ofRows
private theorem box27489_15_gram1_run0_eq : (box27489_15_gram0_left.bind (run row27489Orientation.signs 10 0x5021321021303210213032102130617432717621)) = box27489_15_gram1_run0 := by decide +kernel

private theorem box27489_15_gram1_run : box27489_15_gram0_left.bind (run row27489Orientation.signs 10 0x5021321021303210213032102130617432717621) = box27489_15_gram1_run0 :=
  box27489_15_gram1_run0_eq

private def box27489_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram1_run0 0 0 0 7 (82194819292835) false).map Grid.toRows)
private def box27489_15_gram1_left : Option (Grid 12) := box27489_15_gram1_leftRows.map Grid.ofRows
private theorem box27489_15_gram1_left_eq : splitChild? row27489Orientation.signs box27489_15_gram1_run0 0 0 0 7 (82194819292835) false = box27489_15_gram1_left := by decide +kernel

private def box27489_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram1_run0 0 0 0 7 (82194819292835) true).map Grid.toRows)
private def box27489_15_gram1_right : Option (Grid 12) := box27489_15_gram1_rightRows.map Grid.ofRows
private theorem box27489_15_gram1_right_eq : splitChild? row27489Orientation.signs box27489_15_gram1_run0 0 0 0 7 (82194819292835) true = box27489_15_gram1_right := by decide +kernel

private def box27489_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram1_left.bind (run row27489Orientation.signs 6 0x954191736372547173217130))).map Grid.toRows)
private def box27489_15_gram2_run0 : Option (Grid 12) := box27489_15_gram2_run0Rows.map Grid.ofRows
private theorem box27489_15_gram2_run0_eq : (box27489_15_gram1_left.bind (run row27489Orientation.signs 6 0x954191736372547173217130)) = box27489_15_gram2_run0 := by decide +kernel

private theorem box27489_15_gram2_run : box27489_15_gram1_left.bind (run row27489Orientation.signs 6 0x954191736372547173217130) = box27489_15_gram2_run0 :=
  box27489_15_gram2_run0_eq

private def box27489_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram2_run0 0 0 0 7 (56035595623218) false).map Grid.toRows)
private def box27489_15_gram2_left : Option (Grid 12) := box27489_15_gram2_leftRows.map Grid.ofRows
private theorem box27489_15_gram2_left_eq : splitChild? row27489Orientation.signs box27489_15_gram2_run0 0 0 0 7 (56035595623218) false = box27489_15_gram2_left := by decide +kernel

private def box27489_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram2_run0 0 0 0 7 (56035595623218) true).map Grid.toRows)
private def box27489_15_gram2_right : Option (Grid 12) := box27489_15_gram2_rightRows.map Grid.ofRows
private theorem box27489_15_gram2_right_eq : splitChild? row27489Orientation.signs box27489_15_gram2_run0 0 0 0 7 (56035595623218) true = box27489_15_gram2_right := by decide +kernel

private def box27489_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram2_left.bind (run row27489Orientation.signs 32 0x21969265619461746593657392735273956391639653916296529732763295326532913261326321213053103210639592659573927352735073965391526521532150219570327073507130213032109573927352739073925370535021537073502130732032105073532150212130957392703270))).map Grid.toRows)
private def box27489_15_gram3_run0 : Option (Grid 12) := box27489_15_gram3_run0Rows.map Grid.ofRows
private theorem box27489_15_gram3_run0_eq : (box27489_15_gram2_left.bind (run row27489Orientation.signs 32 0x21969265619461746593657392735273956391639653916296529732763295326532913261326321213053103210639592659573927352735073965391526521532150219570327073507130213032109573927352739073925370535021537073502130732032105073532150212130957392703270)) = box27489_15_gram3_run0 := by decide +kernel

private def box27489_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram3_run0.bind (run row27489Orientation.signs 27 0x219692656194617465936573927352739563916396539162965297327632953265329132613263212130531032106395926595739273))).map Grid.toRows)
private def box27489_15_gram3_run32 : Option (Grid 12) := box27489_15_gram3_run32Rows.map Grid.ofRows
private theorem box27489_15_gram3_run32_eq : (box27489_15_gram3_run0.bind (run row27489Orientation.signs 27 0x219692656194617465936573927352739563916396539162965297327632953265329132613263212130531032106395926595739273)) = box27489_15_gram3_run32 := by decide +kernel

private theorem box27489_15_gram3_run : box27489_15_gram2_left.bind (run row27489Orientation.signs 59 0x21969265619461746593657392735273956391639653916296529732763295326532913261326321213053103210639592659573927352735073965391526521532150219570327073507130213032109573927352739073925370535021537073502130732032105073532150212130957392703270) = box27489_15_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 27 0x21969265619461746593657392735273956391639653916296529732763295326532913261326321213053103210639592659573927352735073965391526521532150219570327073507130213032109573927352739073925370535021537073502130732032105073532150212130957392703270 box27489_15_gram3_run0_eq (box27489_15_gram3_run32_eq)

def box27489_15_gram3 : Tree 12 := .close 59 0x21969265619461746593657392735273956391639653916296529732763295326532913261326321213053103210639592659573927352735073965391526521532150219570327073507130213032109573927352739073925370535021537073502130732032105073532150212130957392703270
private theorem box27489_15_gram3_checked : box27489_15_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram3_run (by decide +kernel)

private def box27489_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram2_right.bind (run row27489Orientation.signs 17 0x63947620609492649631423140316394967043509573507360725471437171307310))).map Grid.toRows)
private def box27489_15_gram4_run0 : Option (Grid 12) := box27489_15_gram4_run0Rows.map Grid.ofRows
private theorem box27489_15_gram4_run0_eq : (box27489_15_gram2_right.bind (run row27489Orientation.signs 17 0x63947620609492649631423140316394967043509573507360725471437171307310)) = box27489_15_gram4_run0 := by decide +kernel

private theorem box27489_15_gram4_run : box27489_15_gram2_right.bind (run row27489Orientation.signs 17 0x63947620609492649631423140316394967043509573507360725471437171307310) = box27489_15_gram4_run0 :=
  box27489_15_gram4_run0_eq

private def box27489_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram4_run0 0 0 1 7 (-126503515231175) false).map Grid.toRows)
private def box27489_15_gram4_left : Option (Grid 12) := box27489_15_gram4_leftRows.map Grid.ofRows
private theorem box27489_15_gram4_left_eq : splitChild? row27489Orientation.signs box27489_15_gram4_run0 0 0 1 7 (-126503515231175) false = box27489_15_gram4_left := by decide +kernel

private def box27489_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram4_run0 0 0 1 7 (-126503515231175) true).map Grid.toRows)
private def box27489_15_gram4_right : Option (Grid 12) := box27489_15_gram4_rightRows.map Grid.ofRows
private theorem box27489_15_gram4_right_eq : splitChild? row27489Orientation.signs box27489_15_gram4_run0 0 0 1 7 (-126503515231175) true = box27489_15_gram4_right := by decide +kernel

private def box27489_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram4_left.bind (run row27489Orientation.signs 32 0x716476936193967391739763637273217690976096402130762032106394609490734051963170314031502143507130213073103210976496732173507363726072547143713271703176217310))).map Grid.toRows)
private def box27489_15_gram5_run0 : Option (Grid 12) := box27489_15_gram5_run0Rows.map Grid.ofRows
private theorem box27489_15_gram5_run0_eq : (box27489_15_gram4_left.bind (run row27489Orientation.signs 32 0x716476936193967391739763637273217690976096402130762032106394609490734051963170314031502143507130213073103210976496732173507363726072547143713271703176217310)) = box27489_15_gram5_run0 := by decide +kernel

private def box27489_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram5_run0.bind (run row27489Orientation.signs 7 0x7164769361939673917397636372))).map Grid.toRows)
private def box27489_15_gram5_run32 : Option (Grid 12) := box27489_15_gram5_run32Rows.map Grid.ofRows
private theorem box27489_15_gram5_run32_eq : (box27489_15_gram5_run0.bind (run row27489Orientation.signs 7 0x7164769361939673917397636372)) = box27489_15_gram5_run32 := by decide +kernel

private theorem box27489_15_gram5_run : box27489_15_gram4_left.bind (run row27489Orientation.signs 39 0x716476936193967391739763637273217690976096402130762032106394609490734051963170314031502143507130213073103210976496732173507363726072547143713271703176217310) = box27489_15_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 7 0x716476936193967391739763637273217690976096402130762032106394609490734051963170314031502143507130213073103210976496732173507363726072547143713271703176217310 box27489_15_gram5_run0_eq (box27489_15_gram5_run32_eq)

def box27489_15_gram5 : Tree 12 := .close 39 0x716476936193967391739763637273217690976096402130762032106394609490734051963170314031502143507130213073103210976496732173507363726072547143713271703176217310
private theorem box27489_15_gram5_checked : box27489_15_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram5_run (by decide +kernel)

private def box27489_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram4_right.bind (run row27489Orientation.signs 17 0x60949764403143507620609450739653925353414031435095406394657454714371))).map Grid.toRows)
private def box27489_15_gram6_run0 : Option (Grid 12) := box27489_15_gram6_run0Rows.map Grid.ofRows
private theorem box27489_15_gram6_run0_eq : (box27489_15_gram4_right.bind (run row27489Orientation.signs 17 0x60949764403143507620609450739653925353414031435095406394657454714371)) = box27489_15_gram6_run0 := by decide +kernel

private theorem box27489_15_gram6_run : box27489_15_gram4_right.bind (run row27489Orientation.signs 17 0x60949764403143507620609450739653925353414031435095406394657454714371) = box27489_15_gram6_run0 :=
  box27489_15_gram6_run0_eq

private def box27489_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram6_run0 0 0 0 7 (69115207458026) false).map Grid.toRows)
private def box27489_15_gram6_left : Option (Grid 12) := box27489_15_gram6_leftRows.map Grid.ofRows
private theorem box27489_15_gram6_left_eq : splitChild? row27489Orientation.signs box27489_15_gram6_run0 0 0 0 7 (69115207458026) false = box27489_15_gram6_left := by decide +kernel

private def box27489_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram6_run0 0 0 0 7 (69115207458026) true).map Grid.toRows)
private def box27489_15_gram6_right : Option (Grid 12) := box27489_15_gram6_rightRows.map Grid.ofRows
private theorem box27489_15_gram6_right_eq : splitChild? row27489Orientation.signs box27489_15_gram6_run0 0 0 0 7 (69115207458026) true = box27489_15_gram6_right := by decide +kernel

private def box27489_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram6_left.bind (run row27489Orientation.signs 32 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174976492649073967290729532425153414031762160219270435021307620321052976094617497649264907396729072425140317621652160215021927043502130762032105297609461749764926490739072425176216021502192704270213076203210529760946174976492649073967242514031762160219270427043509540762060946174976492645271425140316021502196704350213076203210609490735071403160215021435021309764957350739670327076207310))).map Grid.toRows)
private def box27489_15_gram7_run0 : Option (Grid 12) := box27489_15_gram7_run0Rows.map Grid.ofRows
private theorem box27489_15_gram7_run0_eq : (box27489_15_gram6_left.bind (run row27489Orientation.signs 32 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174976492649073967290729532425153414031762160219270435021307620321052976094617497649264907396729072425140317621652160215021927043502130762032105297609461749764926490739072425176216021502192704270213076203210529760946174976492649073967242514031762160219270427043509540762060946174976492645271425140316021502196704350213076203210609490735071403160215021435021309764957350739670327076207310)) = box27489_15_gram7_run0 := by decide +kernel

private def box27489_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram7_run0.bind (run row27489Orientation.signs 32 0x91646193916363729162913276909670927076407620612060949173907373929764926496724251762192704270213076203210529763956094657461749764926490739672907295324251534140317621602192704350213076203210529760946174976492649073967290724251403176216521602150219270435021307620321052976094617497649264907390724251762160215021927042702130762032105297609461749764926490739672425140317621602192704270))).map Grid.toRows)
private def box27489_15_gram7_run32 : Option (Grid 12) := box27489_15_gram7_run32Rows.map Grid.ofRows
private theorem box27489_15_gram7_run32_eq : (box27489_15_gram7_run0.bind (run row27489Orientation.signs 32 0x91646193916363729162913276909670927076407620612060949173907373929764926496724251762192704270213076203210529763956094657461749764926490739672907295324251534140317621602192704350213076203210529760946174976492649073967290724251403176216521602150219270435021307620321052976094617497649264907390724251762160215021927042702130762032105297609461749764926490739672425140317621602192704270)) = box27489_15_gram7_run32 := by decide +kernel

private def box27489_15_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram7_run32.bind (run row27489Orientation.signs 32 0x916461939163637291629132769096709270764076206120609491739073739297649264967242517621927042702130762032105297639560946574617497649264907396729072953242515341403176216021927043502130762032105297609461749764926490739672907242514031762165216021502192704350))).map Grid.toRows)
private def box27489_15_gram7_run64 : Option (Grid 12) := box27489_15_gram7_run64Rows.map Grid.ofRows
private theorem box27489_15_gram7_run64_eq : (box27489_15_gram7_run32.bind (run row27489Orientation.signs 32 0x916461939163637291629132769096709270764076206120609491739073739297649264967242517621927042702130762032105297639560946574617497649264907396729072953242515341403176216021927043502130762032105297609461749764926490739672907242514031762165216021502192704350)) = box27489_15_gram7_run64 := by decide +kernel

private def box27489_15_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram7_run64.bind (run row27489Orientation.signs 31 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174))).map Grid.toRows)
private def box27489_15_gram7_run96 : Option (Grid 12) := box27489_15_gram7_run96Rows.map Grid.ofRows
private theorem box27489_15_gram7_run96_eq : (box27489_15_gram7_run64.bind (run row27489Orientation.signs 31 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174)) = box27489_15_gram7_run96 := by decide +kernel

private theorem box27489_15_gram7_run : box27489_15_gram6_left.bind (run row27489Orientation.signs 127 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174976492649073967290729532425153414031762160219270435021307620321052976094617497649264907396729072425140317621652160215021927043502130762032105297609461749764926490739072425176216021502192704270213076203210529760946174976492649073967242514031762160219270427043509540762060946174976492645271425140316021502196704350213076203210609490735071403160215021435021309764957350739670327076207310) = box27489_15_gram7_run96 :=
  run_from_eq row27489Orientation.signs 32 95 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174976492649073967290729532425153414031762160219270435021307620321052976094617497649264907396729072425140317621652160215021927043502130762032105297609461749764926490739072425176216021502192704270213076203210529760946174976492649073967242514031762160219270427043509540762060946174976492645271425140316021502196704350213076203210609490735071403160215021435021309764957350739670327076207310 box27489_15_gram7_run0_eq (run_from_eq row27489Orientation.signs 32 63 0x91646193916363729162913276909670927076407620612060949173907373929764926496724251762192704270213076203210529763956094657461749764926490739672907295324251534140317621602192704350213076203210529760946174976492649073967290724251403176216521602150219270435021307620321052976094617497649264907390724251762160215021927042702130762032105297609461749764926490739672425140317621602192704270 box27489_15_gram7_run32_eq (run_from_eq row27489Orientation.signs 32 31 0x916461939163637291629132769096709270764076206120609491739073739297649264967242517621927042702130762032105297639560946574617497649264907396729072953242515341403176216021927043502130762032105297609461749764926490739672907242514031762165216021502192704350 box27489_15_gram7_run64_eq (box27489_15_gram7_run96_eq)))

def box27489_15_gram7 : Tree 12 := .close 127 0x9164619391636372916291327690967092707640762061206094917390737392976492649672425176219270427021307620321052976395609465746174976492649073967290729532425153414031762160219270435021307620321052976094617497649264907396729072425140317621652160215021927043502130762032105297609461749764926490739072425176216021502192704270213076203210529760946174976492649073967242514031762160219270427043509540762060946174976492645271425140316021502196704350213076203210609490735071403160215021435021309764957350739670327076207310
private theorem box27489_15_gram7_checked : box27489_15_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram7_run (by decide +kernel)

private def box27489_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram6_right.bind (run row27489Orientation.signs 10 0x7096976490739653637260723270764076207310))).map Grid.toRows)
private def box27489_15_gram8_run0 : Option (Grid 12) := box27489_15_gram8_run0Rows.map Grid.ofRows
private theorem box27489_15_gram8_run0_eq : (box27489_15_gram6_right.bind (run row27489Orientation.signs 10 0x7096976490739653637260723270764076207310)) = box27489_15_gram8_run0 := by decide +kernel

private theorem box27489_15_gram8_run : box27489_15_gram6_right.bind (run row27489Orientation.signs 10 0x7096976490739653637260723270764076207310) = box27489_15_gram8_run0 :=
  box27489_15_gram8_run0_eq

def box27489_15_gram8 : Tree 12 := .close 10 0x7096976490739653637260723270764076207310
private theorem box27489_15_gram8_checked : box27489_15_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram8_run (by decide +kernel)

def box27489_15_gram6 : Tree 12 := .split 17 0x60949764403143507620609450739653925353414031435095406394657454714371 0 7 (69115207458026) box27489_15_gram7 box27489_15_gram8
private theorem box27489_15_gram6_checked : box27489_15_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_15_gram6_run box27489_15_gram6_left_eq box27489_15_gram6_right_eq box27489_15_gram7_checked box27489_15_gram8_checked

def box27489_15_gram4 : Tree 12 := .split 17 0x63947620609492649631423140316394967043509573507360725471437171307310 1 7 (-126503515231175) box27489_15_gram5 box27489_15_gram6
private theorem box27489_15_gram4_checked : box27489_15_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_15_gram4_run box27489_15_gram4_left_eq box27489_15_gram4_right_eq box27489_15_gram5_checked box27489_15_gram6_checked

def box27489_15_gram2 : Tree 12 := .split 6 0x954191736372547173217130 0 7 (56035595623218) box27489_15_gram3 box27489_15_gram4
private theorem box27489_15_gram2_checked : box27489_15_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram2_run box27489_15_gram2_left_eq box27489_15_gram2_right_eq box27489_15_gram3_checked box27489_15_gram4_checked

private def box27489_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram1_right.bind (run row27489Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27489_15_gram9_run0 : Option (Grid 12) := box27489_15_gram9_run0Rows.map Grid.ofRows
private theorem box27489_15_gram9_run0_eq : (box27489_15_gram1_right.bind (run row27489Orientation.signs 1 0x3071)) = box27489_15_gram9_run0 := by decide +kernel

private theorem box27489_15_gram9_run : box27489_15_gram1_right.bind (run row27489Orientation.signs 1 0x3071) = box27489_15_gram9_run0 :=
  box27489_15_gram9_run0_eq

def box27489_15_gram9 : Tree 12 := .close 1 0x3071
private theorem box27489_15_gram9_checked : box27489_15_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram9_run (by decide +kernel)

def box27489_15_gram1 : Tree 12 := .split 10 0x5021321021303210213032102130617432717621 0 7 (82194819292835) box27489_15_gram2 box27489_15_gram9
private theorem box27489_15_gram1_checked : box27489_15_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram1_run box27489_15_gram1_left_eq box27489_15_gram1_right_eq box27489_15_gram2_checked box27489_15_gram9_checked

private def box27489_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram0_right.bind (run row27489Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27489_15_gram10_run0 : Option (Grid 12) := box27489_15_gram10_run0Rows.map Grid.ofRows
private theorem box27489_15_gram10_run0_eq : (box27489_15_gram0_right.bind (run row27489Orientation.signs 1 0x9174)) = box27489_15_gram10_run0 := by decide +kernel

private theorem box27489_15_gram10_run : box27489_15_gram0_right.bind (run row27489Orientation.signs 1 0x9174) = box27489_15_gram10_run0 :=
  box27489_15_gram10_run0_eq

private def box27489_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram10_run0 0 0 0 7 (104378767073559) false).map Grid.toRows)
private def box27489_15_gram10_left : Option (Grid 12) := box27489_15_gram10_leftRows.map Grid.ofRows
private theorem box27489_15_gram10_left_eq : splitChild? row27489Orientation.signs box27489_15_gram10_run0 0 0 0 7 (104378767073559) false = box27489_15_gram10_left := by decide +kernel

private def box27489_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram10_run0 0 0 0 7 (104378767073559) true).map Grid.toRows)
private def box27489_15_gram10_right : Option (Grid 12) := box27489_15_gram10_rightRows.map Grid.ofRows
private theorem box27489_15_gram10_right_eq : splitChild? row27489Orientation.signs box27489_15_gram10_run0 0 0 0 7 (104378767073559) true = box27489_15_gram10_right := by decide +kernel

private theorem box27489_15_gram11_run : box27489_15_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_15_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_15_gram10_left

private def box27489_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram10_left 0 0 1 7 (-73501235627123) false).map Grid.toRows)
private def box27489_15_gram11_left : Option (Grid 12) := box27489_15_gram11_leftRows.map Grid.ofRows
private theorem box27489_15_gram11_left_eq : splitChild? row27489Orientation.signs box27489_15_gram10_left 0 0 1 7 (-73501235627123) false = box27489_15_gram11_left := by decide +kernel

private def box27489_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram10_left 0 0 1 7 (-73501235627123) true).map Grid.toRows)
private def box27489_15_gram11_right : Option (Grid 12) := box27489_15_gram11_rightRows.map Grid.ofRows
private theorem box27489_15_gram11_right_eq : splitChild? row27489Orientation.signs box27489_15_gram10_left 0 0 1 7 (-73501235627123) true = box27489_15_gram11_right := by decide +kernel

private theorem box27489_15_gram12_run : box27489_15_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_15_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_15_gram11_left

private def box27489_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram11_left 0 0 0 7 (67127569513580) false).map Grid.toRows)
private def box27489_15_gram12_left : Option (Grid 12) := box27489_15_gram12_leftRows.map Grid.ofRows
private theorem box27489_15_gram12_left_eq : splitChild? row27489Orientation.signs box27489_15_gram11_left 0 0 0 7 (67127569513580) false = box27489_15_gram12_left := by decide +kernel

private def box27489_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram11_left 0 0 0 7 (67127569513580) true).map Grid.toRows)
private def box27489_15_gram12_right : Option (Grid 12) := box27489_15_gram12_rightRows.map Grid.ofRows
private theorem box27489_15_gram12_right_eq : splitChild? row27489Orientation.signs box27489_15_gram11_left 0 0 0 7 (67127569513580) true = box27489_15_gram12_right := by decide +kernel

private def box27489_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram12_left.bind (run row27489Orientation.signs 18 0x425176217320321021303210547160215021213032102130321021303210213032103270))).map Grid.toRows)
private def box27489_15_gram13_run0 : Option (Grid 12) := box27489_15_gram13_run0Rows.map Grid.ofRows
private theorem box27489_15_gram13_run0_eq : (box27489_15_gram12_left.bind (run row27489Orientation.signs 18 0x425176217320321021303210547160215021213032102130321021303210213032103270)) = box27489_15_gram13_run0 := by decide +kernel

private theorem box27489_15_gram13_run : box27489_15_gram12_left.bind (run row27489Orientation.signs 18 0x425176217320321021303210547160215021213032102130321021303210213032103270) = box27489_15_gram13_run0 :=
  box27489_15_gram13_run0_eq

private def box27489_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram13_run0 0 0 0 7 (48501970733591) false).map Grid.toRows)
private def box27489_15_gram13_left : Option (Grid 12) := box27489_15_gram13_leftRows.map Grid.ofRows
private theorem box27489_15_gram13_left_eq : splitChild? row27489Orientation.signs box27489_15_gram13_run0 0 0 0 7 (48501970733591) false = box27489_15_gram13_left := by decide +kernel

private def box27489_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram13_run0 0 0 0 7 (48501970733591) true).map Grid.toRows)
private def box27489_15_gram13_right : Option (Grid 12) := box27489_15_gram13_rightRows.map Grid.ofRows
private theorem box27489_15_gram13_right_eq : splitChild? row27489Orientation.signs box27489_15_gram13_run0 0 0 0 7 (48501970733591) true = box27489_15_gram13_right := by decide +kernel

private def box27489_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_15_gram14_run0 : Option (Grid 12) := box27489_15_gram14_run0Rows.map Grid.ofRows
private theorem box27489_15_gram14_run0_eq : (box27489_15_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_15_gram14_run0 := by decide +kernel

private theorem box27489_15_gram14_run : box27489_15_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_15_gram14_run0 :=
  box27489_15_gram14_run0_eq

def box27489_15_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_15_gram14_checked : box27489_15_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram14_run (by decide +kernel)

private def box27489_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram13_right.bind (run row27489Orientation.signs 32 0x219391739163632161206395609461749264916490739653953240519541762165216321547042709170713021307320612053105210321063956094657461749764926496535471427150714051954192317621652163215021957091707130213073205310521032106174976492649653657150719541762165216321532150214270764095402130639460945073637254714371407195415321967043703270917071307310))).map Grid.toRows)
private def box27489_15_gram15_run0 : Option (Grid 12) := box27489_15_gram15_run0Rows.map Grid.ofRows
private theorem box27489_15_gram15_run0_eq : (box27489_15_gram13_right.bind (run row27489Orientation.signs 32 0x219391739163632161206395609461749264916490739653953240519541762165216321547042709170713021307320612053105210321063956094657461749764926496535471427150714051954192317621652163215021957091707130213073205310521032106174976492649653657150719541762165216321532150214270764095402130639460945073637254714371407195415321967043703270917071307310)) = box27489_15_gram15_run0 := by decide +kernel

private def box27489_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram15_run0.bind (run row27489Orientation.signs 32 0x2193917391636321612063956094617492649164907396539532405195417621652163215470427091707130213073206120531052103210639560946574617497649264965354714271507140519541923176216521632150219570917071302130732053105210))).map Grid.toRows)
private def box27489_15_gram15_run32 : Option (Grid 12) := box27489_15_gram15_run32Rows.map Grid.ofRows
private theorem box27489_15_gram15_run32_eq : (box27489_15_gram15_run0.bind (run row27489Orientation.signs 32 0x2193917391636321612063956094617492649164907396539532405195417621652163215470427091707130213073206120531052103210639560946574617497649264965354714271507140519541923176216521632150219570917071302130732053105210)) = box27489_15_gram15_run32 := by decide +kernel

private def box27489_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram15_run32.bind (run row27489Orientation.signs 20 0x21939173916363216120639560946174926491649073965395324051954176216521632154704270))).map Grid.toRows)
private def box27489_15_gram15_run64 : Option (Grid 12) := box27489_15_gram15_run64Rows.map Grid.ofRows
private theorem box27489_15_gram15_run64_eq : (box27489_15_gram15_run32.bind (run row27489Orientation.signs 20 0x21939173916363216120639560946174926491649073965395324051954176216521632154704270)) = box27489_15_gram15_run64 := by decide +kernel

private theorem box27489_15_gram15_run : box27489_15_gram13_right.bind (run row27489Orientation.signs 84 0x219391739163632161206395609461749264916490739653953240519541762165216321547042709170713021307320612053105210321063956094657461749764926496535471427150714051954192317621652163215021957091707130213073205310521032106174976492649653657150719541762165216321532150214270764095402130639460945073637254714371407195415321967043703270917071307310) = box27489_15_gram15_run64 :=
  run_from_eq row27489Orientation.signs 32 52 0x219391739163632161206395609461749264916490739653953240519541762165216321547042709170713021307320612053105210321063956094657461749764926496535471427150714051954192317621652163215021957091707130213073205310521032106174976492649653657150719541762165216321532150214270764095402130639460945073637254714371407195415321967043703270917071307310 box27489_15_gram15_run0_eq (run_from_eq row27489Orientation.signs 32 20 0x2193917391636321612063956094617492649164907396539532405195417621652163215470427091707130213073206120531052103210639560946574617497649264965354714271507140519541923176216521632150219570917071302130732053105210 box27489_15_gram15_run32_eq (box27489_15_gram15_run64_eq))

def box27489_15_gram15 : Tree 12 := .close 84 0x219391739163632161206395609461749264916490739653953240519541762165216321547042709170713021307320612053105210321063956094657461749764926496535471427150714051954192317621652163215021957091707130213073205310521032106174976492649653657150719541762165216321532150214270764095402130639460945073637254714371407195415321967043703270917071307310
private theorem box27489_15_gram15_checked : box27489_15_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram15_run (by decide +kernel)

def box27489_15_gram13 : Tree 12 := .split 18 0x425176217320321021303210547160215021213032102130321021303210213032103270 0 7 (48501970733591) box27489_15_gram14 box27489_15_gram15
private theorem box27489_15_gram13_checked : box27489_15_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram13_run box27489_15_gram13_left_eq box27489_15_gram13_right_eq box27489_15_gram14_checked box27489_15_gram15_checked

private theorem box27489_15_gram16_run : box27489_15_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_15_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_15_gram12_right

private def box27489_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram12_right 0 0 1 7 (-93374911652238) false).map Grid.toRows)
private def box27489_15_gram16_left : Option (Grid 12) := box27489_15_gram16_leftRows.map Grid.ofRows
private theorem box27489_15_gram16_left_eq : splitChild? row27489Orientation.signs box27489_15_gram12_right 0 0 1 7 (-93374911652238) false = box27489_15_gram16_left := by decide +kernel

private def box27489_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram12_right 0 0 1 7 (-93374911652238) true).map Grid.toRows)
private def box27489_15_gram16_right : Option (Grid 12) := box27489_15_gram16_rightRows.map Grid.ofRows
private theorem box27489_15_gram16_right_eq : splitChild? row27489Orientation.signs box27489_15_gram12_right 0 0 1 7 (-93374911652238) true = box27489_15_gram16_right := by decide +kernel

private def box27489_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram16_left.bind (run row27489Orientation.signs 4 0x6094967060727621))).map Grid.toRows)
private def box27489_15_gram17_run0 : Option (Grid 12) := box27489_15_gram17_run0Rows.map Grid.ofRows
private theorem box27489_15_gram17_run0_eq : (box27489_15_gram16_left.bind (run row27489Orientation.signs 4 0x6094967060727621)) = box27489_15_gram17_run0 := by decide +kernel

private theorem box27489_15_gram17_run : box27489_15_gram16_left.bind (run row27489Orientation.signs 4 0x6094967060727621) = box27489_15_gram17_run0 :=
  box27489_15_gram17_run0_eq

private def box27489_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram17_run0 0 0 0 7 (85753168293569) false).map Grid.toRows)
private def box27489_15_gram17_left : Option (Grid 12) := box27489_15_gram17_leftRows.map Grid.ofRows
private theorem box27489_15_gram17_left_eq : splitChild? row27489Orientation.signs box27489_15_gram17_run0 0 0 0 7 (85753168293569) false = box27489_15_gram17_left := by decide +kernel

private def box27489_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram17_run0 0 0 0 7 (85753168293569) true).map Grid.toRows)
private def box27489_15_gram17_right : Option (Grid 12) := box27489_15_gram17_rightRows.map Grid.ofRows
private theorem box27489_15_gram17_right_eq : splitChild? row27489Orientation.signs box27489_15_gram17_run0 0 0 0 7 (85753168293569) true = box27489_15_gram17_right := by decide +kernel

private def box27489_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram17_left.bind (run row27489Orientation.signs 4 0x9670762060949670))).map Grid.toRows)
private def box27489_15_gram18_run0 : Option (Grid 12) := box27489_15_gram18_run0Rows.map Grid.ofRows
private theorem box27489_15_gram18_run0_eq : (box27489_15_gram17_left.bind (run row27489Orientation.signs 4 0x9670762060949670)) = box27489_15_gram18_run0 := by decide +kernel

private theorem box27489_15_gram18_run : box27489_15_gram17_left.bind (run row27489Orientation.signs 4 0x9670762060949670) = box27489_15_gram18_run0 :=
  box27489_15_gram18_run0_eq

private def box27489_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram18_run0 0 0 1 7 (-103311749664796) false).map Grid.toRows)
private def box27489_15_gram18_left : Option (Grid 12) := box27489_15_gram18_leftRows.map Grid.ofRows
private theorem box27489_15_gram18_left_eq : splitChild? row27489Orientation.signs box27489_15_gram18_run0 0 0 1 7 (-103311749664796) false = box27489_15_gram18_left := by decide +kernel

private def box27489_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram18_run0 0 0 1 7 (-103311749664796) true).map Grid.toRows)
private def box27489_15_gram18_right : Option (Grid 12) := box27489_15_gram18_rightRows.map Grid.ofRows
private theorem box27489_15_gram18_right_eq : splitChild? row27489Orientation.signs box27489_15_gram18_run0 0 0 1 7 (-103311749664796) true = box27489_15_gram18_right := by decide +kernel

private def box27489_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram18_left.bind (run row27489Orientation.signs 6 0x976496706072764076206094))).map Grid.toRows)
private def box27489_15_gram19_run0 : Option (Grid 12) := box27489_15_gram19_run0Rows.map Grid.ofRows
private theorem box27489_15_gram19_run0_eq : (box27489_15_gram18_left.bind (run row27489Orientation.signs 6 0x976496706072764076206094)) = box27489_15_gram19_run0 := by decide +kernel

private theorem box27489_15_gram19_run : box27489_15_gram18_left.bind (run row27489Orientation.signs 6 0x976496706072764076206094) = box27489_15_gram19_run0 :=
  box27489_15_gram19_run0_eq

private def box27489_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram19_run0 0 0 0 7 (76440368903574) false).map Grid.toRows)
private def box27489_15_gram19_left : Option (Grid 12) := box27489_15_gram19_leftRows.map Grid.ofRows
private theorem box27489_15_gram19_left_eq : splitChild? row27489Orientation.signs box27489_15_gram19_run0 0 0 0 7 (76440368903574) false = box27489_15_gram19_left := by decide +kernel

private def box27489_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram19_run0 0 0 0 7 (76440368903574) true).map Grid.toRows)
private def box27489_15_gram19_right : Option (Grid 12) := box27489_15_gram19_rightRows.map Grid.ofRows
private theorem box27489_15_gram19_right_eq : splitChild? row27489Orientation.signs box27489_15_gram19_run0 0 0 0 7 (76440368903574) true = box27489_15_gram19_right := by decide +kernel

private def box27489_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram19_left.bind (run row27489Orientation.signs 7 0x7096607296707640762060944071))).map Grid.toRows)
private def box27489_15_gram20_run0 : Option (Grid 12) := box27489_15_gram20_run0Rows.map Grid.ofRows
private theorem box27489_15_gram20_run0_eq : (box27489_15_gram19_left.bind (run row27489Orientation.signs 7 0x7096607296707640762060944071)) = box27489_15_gram20_run0 := by decide +kernel

private theorem box27489_15_gram20_run : box27489_15_gram19_left.bind (run row27489Orientation.signs 7 0x7096607296707640762060944071) = box27489_15_gram20_run0 :=
  box27489_15_gram20_run0_eq

def box27489_15_gram20 : Tree 12 := .close 7 0x7096607296707640762060944071
private theorem box27489_15_gram20_checked : box27489_15_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram20_run (by decide +kernel)

private def box27489_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram19_right.bind (run row27489Orientation.signs 9 0x709660949764907360729670764076207310))).map Grid.toRows)
private def box27489_15_gram21_run0 : Option (Grid 12) := box27489_15_gram21_run0Rows.map Grid.ofRows
private theorem box27489_15_gram21_run0_eq : (box27489_15_gram19_right.bind (run row27489Orientation.signs 9 0x709660949764907360729670764076207310)) = box27489_15_gram21_run0 := by decide +kernel

private theorem box27489_15_gram21_run : box27489_15_gram19_right.bind (run row27489Orientation.signs 9 0x709660949764907360729670764076207310) = box27489_15_gram21_run0 :=
  box27489_15_gram21_run0_eq

def box27489_15_gram21 : Tree 12 := .close 9 0x709660949764907360729670764076207310
private theorem box27489_15_gram21_checked : box27489_15_gram21.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram21_run (by decide +kernel)

def box27489_15_gram19 : Tree 12 := .split 6 0x976496706072764076206094 0 7 (76440368903574) box27489_15_gram20 box27489_15_gram21
private theorem box27489_15_gram19_checked : box27489_15_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram19_run box27489_15_gram19_left_eq box27489_15_gram19_right_eq box27489_15_gram20_checked box27489_15_gram21_checked

private def box27489_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram18_right.bind (run row27489Orientation.signs 11 0x70966072769097609640762090646072764060944071))).map Grid.toRows)
private def box27489_15_gram22_run0 : Option (Grid 12) := box27489_15_gram22_run0Rows.map Grid.ofRows
private theorem box27489_15_gram22_run0_eq : (box27489_15_gram18_right.bind (run row27489Orientation.signs 11 0x70966072769097609640762090646072764060944071)) = box27489_15_gram22_run0 := by decide +kernel

private theorem box27489_15_gram22_run : box27489_15_gram18_right.bind (run row27489Orientation.signs 11 0x70966072769097609640762090646072764060944071) = box27489_15_gram22_run0 :=
  box27489_15_gram22_run0_eq

def box27489_15_gram22 : Tree 12 := .close 11 0x70966072769097609640762090646072764060944071
private theorem box27489_15_gram22_checked : box27489_15_gram22.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram22_run (by decide +kernel)

def box27489_15_gram18 : Tree 12 := .split 4 0x9670762060949670 1 7 (-103311749664796) box27489_15_gram19 box27489_15_gram22
private theorem box27489_15_gram18_checked : box27489_15_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram18_run box27489_15_gram18_left_eq box27489_15_gram18_right_eq box27489_15_gram19_checked box27489_15_gram22_checked

private def box27489_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram17_right.bind (run row27489Orientation.signs 12 0x907697646072706276909670762060946072967076407620))).map Grid.toRows)
private def box27489_15_gram23_run0 : Option (Grid 12) := box27489_15_gram23_run0Rows.map Grid.ofRows
private theorem box27489_15_gram23_run0_eq : (box27489_15_gram17_right.bind (run row27489Orientation.signs 12 0x907697646072706276909670762060946072967076407620)) = box27489_15_gram23_run0 := by decide +kernel

private theorem box27489_15_gram23_run : box27489_15_gram17_right.bind (run row27489Orientation.signs 12 0x907697646072706276909670762060946072967076407620) = box27489_15_gram23_run0 :=
  box27489_15_gram23_run0_eq

def box27489_15_gram23 : Tree 12 := .close 12 0x907697646072706276909670762060946072967076407620
private theorem box27489_15_gram23_checked : box27489_15_gram23.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram23_run (by decide +kernel)

def box27489_15_gram17 : Tree 12 := .split 4 0x6094967060727621 0 7 (85753168293569) box27489_15_gram18 box27489_15_gram23
private theorem box27489_15_gram17_checked : box27489_15_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram17_run box27489_15_gram17_left_eq box27489_15_gram17_right_eq box27489_15_gram18_checked box27489_15_gram23_checked

private def box27489_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram16_right.bind (run row27489Orientation.signs 12 0x607276416174762060949670762060946072967154717641))).map Grid.toRows)
private def box27489_15_gram24_run0 : Option (Grid 12) := box27489_15_gram24_run0Rows.map Grid.ofRows
private theorem box27489_15_gram24_run0_eq : (box27489_15_gram16_right.bind (run row27489Orientation.signs 12 0x607276416174762060949670762060946072967154717641)) = box27489_15_gram24_run0 := by decide +kernel

private theorem box27489_15_gram24_run : box27489_15_gram16_right.bind (run row27489Orientation.signs 12 0x607276416174762060949670762060946072967154717641) = box27489_15_gram24_run0 :=
  box27489_15_gram24_run0_eq

private def box27489_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram24_run0 0 0 0 7 (85753168293569) false).map Grid.toRows)
private def box27489_15_gram24_left : Option (Grid 12) := box27489_15_gram24_leftRows.map Grid.ofRows
private theorem box27489_15_gram24_left_eq : splitChild? row27489Orientation.signs box27489_15_gram24_run0 0 0 0 7 (85753168293569) false = box27489_15_gram24_left := by decide +kernel

private def box27489_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram24_run0 0 0 0 7 (85753168293569) true).map Grid.toRows)
private def box27489_15_gram24_right : Option (Grid 12) := box27489_15_gram24_rightRows.map Grid.ofRows
private theorem box27489_15_gram24_right_eq : splitChild? row27489Orientation.signs box27489_15_gram24_run0 0 0 0 7 (85753168293569) true = box27489_15_gram24_right := by decide +kernel

private def box27489_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram24_left.bind (run row27489Orientation.signs 32 0x5293956392536372736273615361326176419540213076206120321052976395329560946574617497649264906465936372536140519541502176402130762073203210429663956094916492539672637250715361954192312130732032105297509790766395657461749764926491646372427153619541632163704270964095402130762073206320321065749174617497646072425195415021217096407640213076206094507440719670327076207310))).map Grid.toRows)
private def box27489_15_gram25_run0 : Option (Grid 12) := box27489_15_gram25_run0Rows.map Grid.ofRows
private theorem box27489_15_gram25_run0_eq : (box27489_15_gram24_left.bind (run row27489Orientation.signs 32 0x5293956392536372736273615361326176419540213076206120321052976395329560946574617497649264906465936372536140519541502176402130762073203210429663956094916492539672637250715361954192312130732032105297509790766395657461749764926491646372427153619541632163704270964095402130762073206320321065749174617497646072425195415021217096407640213076206094507440719670327076207310)) = box27489_15_gram25_run0 := by decide +kernel

private def box27489_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram25_run0.bind (run row27489Orientation.signs 32 0x52939563925363727362736153613261764195402130762061203210529763953295609465746174976492649064659363725361405195415021764021307620732032104296639560949164925396726372507153619541923121307320321052975097907663956574617497649264916463724271))).map Grid.toRows)
private def box27489_15_gram25_run32 : Option (Grid 12) := box27489_15_gram25_run32Rows.map Grid.ofRows
private theorem box27489_15_gram25_run32_eq : (box27489_15_gram25_run0.bind (run row27489Orientation.signs 32 0x52939563925363727362736153613261764195402130762061203210529763953295609465746174976492649064659363725361405195415021764021307620732032104296639560949164925396726372507153619541923121307320321052975097907663956574617497649264916463724271)) = box27489_15_gram25_run32 := by decide +kernel

private def box27489_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram25_run32.bind (run row27489Orientation.signs 27 0x529395639253637273627361536132617641954021307620612032105297639532956094657461749764926490646593637253614051))).map Grid.toRows)
private def box27489_15_gram25_run64 : Option (Grid 12) := box27489_15_gram25_run64Rows.map Grid.ofRows
private theorem box27489_15_gram25_run64_eq : (box27489_15_gram25_run32.bind (run row27489Orientation.signs 27 0x529395639253637273627361536132617641954021307620612032105297639532956094657461749764926490646593637253614051)) = box27489_15_gram25_run64 := by decide +kernel

private theorem box27489_15_gram25_run : box27489_15_gram24_left.bind (run row27489Orientation.signs 91 0x5293956392536372736273615361326176419540213076206120321052976395329560946574617497649264906465936372536140519541502176402130762073203210429663956094916492539672637250715361954192312130732032105297509790766395657461749764926491646372427153619541632163704270964095402130762073206320321065749174617497646072425195415021217096407640213076206094507440719670327076207310) = box27489_15_gram25_run64 :=
  run_from_eq row27489Orientation.signs 32 59 0x5293956392536372736273615361326176419540213076206120321052976395329560946574617497649264906465936372536140519541502176402130762073203210429663956094916492539672637250715361954192312130732032105297509790766395657461749764926491646372427153619541632163704270964095402130762073206320321065749174617497646072425195415021217096407640213076206094507440719670327076207310 box27489_15_gram25_run0_eq (run_from_eq row27489Orientation.signs 32 27 0x52939563925363727362736153613261764195402130762061203210529763953295609465746174976492649064659363725361405195415021764021307620732032104296639560949164925396726372507153619541923121307320321052975097907663956574617497649264916463724271 box27489_15_gram25_run32_eq (box27489_15_gram25_run64_eq))

def box27489_15_gram25 : Tree 12 := .close 91 0x5293956392536372736273615361326176419540213076206120321052976395329560946574617497649264906465936372536140519541502176402130762073203210429663956094916492539672637250715361954192312130732032105297509790766395657461749764926491646372427153619541632163704270964095402130762073206320321065749174617497646072425195415021217096407640213076206094507440719670327076207310
private theorem box27489_15_gram25_checked : box27489_15_gram25.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram25_run (by decide +kernel)

private def box27489_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram24_right.bind (run row27489Orientation.signs 9 0x709660949764906460727062967076407620))).map Grid.toRows)
private def box27489_15_gram26_run0 : Option (Grid 12) := box27489_15_gram26_run0Rows.map Grid.ofRows
private theorem box27489_15_gram26_run0_eq : (box27489_15_gram24_right.bind (run row27489Orientation.signs 9 0x709660949764906460727062967076407620)) = box27489_15_gram26_run0 := by decide +kernel

private theorem box27489_15_gram26_run : box27489_15_gram24_right.bind (run row27489Orientation.signs 9 0x709660949764906460727062967076407620) = box27489_15_gram26_run0 :=
  box27489_15_gram26_run0_eq

def box27489_15_gram26 : Tree 12 := .close 9 0x709660949764906460727062967076407620
private theorem box27489_15_gram26_checked : box27489_15_gram26.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram26_run (by decide +kernel)

def box27489_15_gram24 : Tree 12 := .split 12 0x607276416174762060949670762060946072967154717641 0 7 (85753168293569) box27489_15_gram25 box27489_15_gram26
private theorem box27489_15_gram24_checked : box27489_15_gram24.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box27489_15_gram24_run box27489_15_gram24_left_eq box27489_15_gram24_right_eq box27489_15_gram25_checked box27489_15_gram26_checked

def box27489_15_gram16 : Tree 12 := .split 0 0x0 1 7 (-93374911652238) box27489_15_gram17 box27489_15_gram24
private theorem box27489_15_gram16_checked : box27489_15_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_15_gram16_run box27489_15_gram16_left_eq box27489_15_gram16_right_eq box27489_15_gram17_checked box27489_15_gram24_checked

def box27489_15_gram12 : Tree 12 := .split 0 0x0 0 7 (67127569513580) box27489_15_gram13 box27489_15_gram16
private theorem box27489_15_gram12_checked : box27489_15_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram12_run box27489_15_gram12_left_eq box27489_15_gram12_right_eq box27489_15_gram13_checked box27489_15_gram16_checked

private def box27489_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram11_right.bind (run row27489Orientation.signs 4 0x7154547171545471))).map Grid.toRows)
private def box27489_15_gram27_run0 : Option (Grid 12) := box27489_15_gram27_run0Rows.map Grid.ofRows
private theorem box27489_15_gram27_run0_eq : (box27489_15_gram11_right.bind (run row27489Orientation.signs 4 0x7154547171545471)) = box27489_15_gram27_run0 := by decide +kernel

private theorem box27489_15_gram27_run : box27489_15_gram11_right.bind (run row27489Orientation.signs 4 0x7154547171545471) = box27489_15_gram27_run0 :=
  box27489_15_gram27_run0_eq

def box27489_15_gram27 : Tree 12 := .close 4 0x7154547171545471
private theorem box27489_15_gram27_checked : box27489_15_gram27.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram27_run (by decide +kernel)

def box27489_15_gram11 : Tree 12 := .split 0 0x0 1 7 (-73501235627123) box27489_15_gram12 box27489_15_gram27
private theorem box27489_15_gram11_checked : box27489_15_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_15_gram11_run box27489_15_gram11_left_eq box27489_15_gram11_right_eq box27489_15_gram12_checked box27489_15_gram27_checked

private def box27489_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram10_right.bind (run row27489Orientation.signs 4 0x4361631060727640))).map Grid.toRows)
private def box27489_15_gram28_run0 : Option (Grid 12) := box27489_15_gram28_run0Rows.map Grid.ofRows
private theorem box27489_15_gram28_run0_eq : (box27489_15_gram10_right.bind (run row27489Orientation.signs 4 0x4361631060727640)) = box27489_15_gram28_run0 := by decide +kernel

private theorem box27489_15_gram28_run : box27489_15_gram10_right.bind (run row27489Orientation.signs 4 0x4361631060727640) = box27489_15_gram28_run0 :=
  box27489_15_gram28_run0_eq

private def box27489_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram28_run0 0 0 1 7 (-73501235627123) false).map Grid.toRows)
private def box27489_15_gram28_left : Option (Grid 12) := box27489_15_gram28_leftRows.map Grid.ofRows
private theorem box27489_15_gram28_left_eq : splitChild? row27489Orientation.signs box27489_15_gram28_run0 0 0 1 7 (-73501235627123) false = box27489_15_gram28_left := by decide +kernel

private def box27489_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_15_gram28_run0 0 0 1 7 (-73501235627123) true).map Grid.toRows)
private def box27489_15_gram28_right : Option (Grid 12) := box27489_15_gram28_rightRows.map Grid.ofRows
private theorem box27489_15_gram28_right_eq : splitChild? row27489Orientation.signs box27489_15_gram28_run0 0 0 1 7 (-73501235627123) true = box27489_15_gram28_right := by decide +kernel

private def box27489_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram28_left.bind (run row27489Orientation.signs 15 0x764076206094906496536072706295417640631063946094657496715471))).map Grid.toRows)
private def box27489_15_gram29_run0 : Option (Grid 12) := box27489_15_gram29_run0Rows.map Grid.ofRows
private theorem box27489_15_gram29_run0_eq : (box27489_15_gram28_left.bind (run row27489Orientation.signs 15 0x764076206094906496536072706295417640631063946094657496715471)) = box27489_15_gram29_run0 := by decide +kernel

private theorem box27489_15_gram29_run : box27489_15_gram28_left.bind (run row27489Orientation.signs 15 0x764076206094906496536072706295417640631063946094657496715471) = box27489_15_gram29_run0 :=
  box27489_15_gram29_run0_eq

def box27489_15_gram29 : Tree 12 := .close 15 0x764076206094906496536072706295417640631063946094657496715471
private theorem box27489_15_gram29_checked : box27489_15_gram29.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27489_15_gram29_run (by decide +kernel)

private def box27489_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_15_gram28_right.bind (run row27489Orientation.signs 4 0x9064607296717641))).map Grid.toRows)
private def box27489_15_gram30_run0 : Option (Grid 12) := box27489_15_gram30_run0Rows.map Grid.ofRows
private theorem box27489_15_gram30_run0_eq : (box27489_15_gram28_right.bind (run row27489Orientation.signs 4 0x9064607296717641)) = box27489_15_gram30_run0 := by decide +kernel

private theorem box27489_15_gram30_run : box27489_15_gram28_right.bind (run row27489Orientation.signs 4 0x9064607296717641) = box27489_15_gram30_run0 :=
  box27489_15_gram30_run0_eq

def box27489_15_gram30 : Tree 12 := .close 4 0x9064607296717641
private theorem box27489_15_gram30_checked : box27489_15_gram30.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27489_15_gram30_run (by decide +kernel)

def box27489_15_gram28 : Tree 12 := .split 4 0x4361631060727640 1 7 (-73501235627123) box27489_15_gram29 box27489_15_gram30
private theorem box27489_15_gram28_checked : box27489_15_gram28.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27489_15_gram28_run box27489_15_gram28_left_eq box27489_15_gram28_right_eq box27489_15_gram29_checked box27489_15_gram30_checked

def box27489_15_gram10 : Tree 12 := .split 1 0x9174 0 7 (104378767073559) box27489_15_gram11 box27489_15_gram28
private theorem box27489_15_gram10_checked : box27489_15_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_15_gram10_run box27489_15_gram10_left_eq box27489_15_gram10_right_eq box27489_15_gram11_checked box27489_15_gram28_checked

def box27489_15_gram0 : Tree 12 := .split 3 0x709471844381 1 7 (-113248587677353) box27489_15_gram1 box27489_15_gram10
private theorem box27489_15_gram0_checked : box27489_15_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_15_start = true :=
  Tree.checkToFrom_split_eq box27489_15_gram0_run box27489_15_gram0_left_eq box27489_15_gram0_right_eq box27489_15_gram1_checked box27489_15_gram10_checked

def box27489_15 : CoherenceTree 12 := .box box27489_15_gram0

theorem box27489_15_checked : box27489_15.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27489_15_gram0)
    box27489_15_start_eq box27489_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
