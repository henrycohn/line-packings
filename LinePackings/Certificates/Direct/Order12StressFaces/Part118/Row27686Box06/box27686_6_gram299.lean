module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram217_right.bind (run row27686Orientation.signs 32 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a273217343727132a37153719731423173212130321043a775a321737132a471a371537173212130321075a32173713273212130321021732130321021733270a3717031))).map Grid.toRows)
private def box27686_6_gram299_run0 : Option (Grid 12) := box27686_6_gram299_run0Rows.map Grid.ofRows
private theorem box27686_6_gram299_run0_eq : (box27686_6_gram217_right.bind (run row27686Orientation.signs 32 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a273217343727132a37153719731423173212130321043a775a321737132a471a371537173212130321075a32173713273212130321021732130321021733270a3717031)) = box27686_6_gram299_run0 := by decide +kernel

private def box27686_6_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram299_run0.bind (run row27686Orientation.signs 31 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a2732173))).map Grid.toRows)
private def box27686_6_gram299_run32 : Option (Grid 12) := box27686_6_gram299_run32Rows.map Grid.ofRows
private theorem box27686_6_gram299_run32_eq : (box27686_6_gram299_run0.bind (run row27686Orientation.signs 31 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a2732173)) = box27686_6_gram299_run32 := by decide +kernel

private theorem box27686_6_gram299_run : box27686_6_gram217_right.bind (run row27686Orientation.signs 63 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a273217343727132a37153719731423173212130321043a775a321737132a471a371537173212130321075a32173713273212130321021732130321021733270a3717031) = box27686_6_gram299_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a273217343727132a37153719731423173212130321043a775a321737132a471a371537173212130321075a32173713273212130321021732130321021733270a3717031 box27686_6_gram299_run0_eq (box27686_6_gram299_run32_eq)

private def box27686_6_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram299_run32 0 0 1 10 (141276120188143) false).map Grid.toRows)
private def box27686_6_gram299_left : Option (Grid 12) := box27686_6_gram299_leftRows.map Grid.ofRows
private theorem box27686_6_gram299_left_eq : splitChild? row27686Orientation.signs box27686_6_gram299_run32 0 0 1 10 (141276120188143) false = box27686_6_gram299_left := by decide +kernel

private def box27686_6_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram299_run32 0 0 1 10 (141276120188143) true).map Grid.toRows)
private def box27686_6_gram299_right : Option (Grid 12) := box27686_6_gram299_rightRows.map Grid.ofRows
private theorem box27686_6_gram299_right_eq : splitChild? row27686Orientation.signs box27686_6_gram299_run32 0 0 1 10 (141276120188143) true = box27686_6_gram299_right := by decide +kernel

private def box27686_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram299_left.bind (run row27686Orientation.signs 15 0x6021502161a587a3b1939143647260724371a6217621732161a57132a621))).map Grid.toRows)
private def box27686_6_gram300_run0 : Option (Grid 12) := box27686_6_gram300_run0Rows.map Grid.ofRows
private theorem box27686_6_gram300_run0_eq : (box27686_6_gram299_left.bind (run row27686Orientation.signs 15 0x6021502161a587a3b1939143647260724371a6217621732161a57132a621)) = box27686_6_gram300_run0 := by decide +kernel

private theorem box27686_6_gram300_run : box27686_6_gram299_left.bind (run row27686Orientation.signs 15 0x6021502161a587a3b1939143647260724371a6217621732161a57132a621) = box27686_6_gram300_run0 :=
  box27686_6_gram300_run0_eq

private def box27686_6_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram300_run0 0 0 1 10 (126115353586426) false).map Grid.toRows)
private def box27686_6_gram300_left : Option (Grid 12) := box27686_6_gram300_leftRows.map Grid.ofRows
private theorem box27686_6_gram300_left_eq : splitChild? row27686Orientation.signs box27686_6_gram300_run0 0 0 1 10 (126115353586426) false = box27686_6_gram300_left := by decide +kernel

private def box27686_6_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram300_run0 0 0 1 10 (126115353586426) true).map Grid.toRows)
private def box27686_6_gram300_right : Option (Grid 12) := box27686_6_gram300_rightRows.map Grid.ofRows
private theorem box27686_6_gram300_right_eq : splitChild? row27686Orientation.signs box27686_6_gram300_run0 0 0 1 10 (126115353586426) true = box27686_6_gram300_right := by decide +kernel

private def box27686_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram300_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b193617397637653b162a6327632b2819160961063b8b39898b6b7839853a382b16287328671857182618621632160219540961061a5827387a175a154a1a471a621a321))).map Grid.toRows)
private def box27686_6_gram301_run0 : Option (Grid 12) := box27686_6_gram301_run0Rows.map Grid.ofRows
private theorem box27686_6_gram301_run0_eq : (box27686_6_gram300_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b193617397637653b162a6327632b2819160961063b8b39898b6b7839853a382b16287328671857182618621632160219540961061a5827387a175a154a1a471a621a321)) = box27686_6_gram301_run0 := by decide +kernel

private def box27686_6_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram301_run0.bind (run row27686Orientation.signs 6 0x81b6b17661a5b794b1936173))).map Grid.toRows)
private def box27686_6_gram301_run32 : Option (Grid 12) := box27686_6_gram301_run32Rows.map Grid.ofRows
private theorem box27686_6_gram301_run32_eq : (box27686_6_gram301_run0.bind (run row27686Orientation.signs 6 0x81b6b17661a5b794b1936173)) = box27686_6_gram301_run32 := by decide +kernel

private theorem box27686_6_gram301_run : box27686_6_gram300_left.bind (run row27686Orientation.signs 38 0x81b6b17661a5b794b193617397637653b162a6327632b2819160961063b8b39898b6b7839853a382b16287328671857182618621632160219540961061a5827387a175a154a1a471a621a321) = box27686_6_gram301_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81b6b17661a5b794b193617397637653b162a6327632b2819160961063b8b39898b6b7839853a382b16287328671857182618621632160219540961061a5827387a175a154a1a471a621a321 box27686_6_gram301_run0_eq (box27686_6_gram301_run32_eq)

def box27686_6_gram301 : Tree 12 := .close 38 0x81b6b17661a5b794b193617397637653b162a6327632b2819160961063b8b39898b6b7839853a382b16287328671857182618621632160219540961061a5827387a175a154a1a471a621a321
private theorem box27686_6_gram301_checked : box27686_6_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram301_run (by decide +kernel)

private def box27686_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram300_right.bind (run row27686Orientation.signs 30 0x61747164649376537632647163b9b39898b69853867163219540961061a564a1857154715371a6216021502161a587a3a273527375a1a471a371a621))).map Grid.toRows)
private def box27686_6_gram302_run0 : Option (Grid 12) := box27686_6_gram302_run0Rows.map Grid.ofRows
private theorem box27686_6_gram302_run0_eq : (box27686_6_gram300_right.bind (run row27686Orientation.signs 30 0x61747164649376537632647163b9b39898b69853867163219540961061a564a1857154715371a6216021502161a587a3a273527375a1a471a371a621)) = box27686_6_gram302_run0 := by decide +kernel

private theorem box27686_6_gram302_run : box27686_6_gram300_right.bind (run row27686Orientation.signs 30 0x61747164649376537632647163b9b39898b69853867163219540961061a564a1857154715371a6216021502161a587a3a273527375a1a471a371a621) = box27686_6_gram302_run0 :=
  box27686_6_gram302_run0_eq

def box27686_6_gram302 : Tree 12 := .close 30 0x61747164649376537632647163b9b39898b69853867163219540961061a564a1857154715371a6216021502161a587a3a273527375a1a471a371a621
private theorem box27686_6_gram302_checked : box27686_6_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram300_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram302_run (by decide +kernel)

def box27686_6_gram300 : Tree 12 := .split 15 0x6021502161a587a3b1939143647260724371a6217621732161a57132a621 1 10 (126115353586426) box27686_6_gram301 box27686_6_gram302
private theorem box27686_6_gram300_checked : box27686_6_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram299_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram300_run box27686_6_gram300_left_eq box27686_6_gram300_right_eq box27686_6_gram301_checked box27686_6_gram302_checked

private def box27686_6_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram299_right.bind (run row27686Orientation.signs 32 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021213032106375617587a375a35273217376327132a371537143717621732163212130321061a5a67575a321737632a13271327032a3715371a621732121303210))).map Grid.toRows)
private def box27686_6_gram303_run0 : Option (Grid 12) := box27686_6_gram303_run0Rows.map Grid.ofRows
private theorem box27686_6_gram303_run0_eq : (box27686_6_gram299_right.bind (run row27686Orientation.signs 32 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021213032106375617587a375a35273217376327132a371537143717621732163212130321061a5a67575a321737632a13271327032a3715371a621732121303210)) = box27686_6_gram303_run0 := by decide +kernel

private def box27686_6_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram303_run0.bind (run row27686Orientation.signs 26 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021))).map Grid.toRows)
private def box27686_6_gram303_run32 : Option (Grid 12) := box27686_6_gram303_run32Rows.map Grid.ofRows
private theorem box27686_6_gram303_run32_eq : (box27686_6_gram303_run0.bind (run row27686Orientation.signs 26 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021)) = box27686_6_gram303_run32 := by decide +kernel

private theorem box27686_6_gram303_run : box27686_6_gram299_right.bind (run row27686Orientation.signs 58 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021213032106375617587a375a35273217376327132a371537143717621732163212130321061a5a67575a321737632a13271327032a3715371a621732121303210) = box27686_6_gram303_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021213032106375617587a375a35273217376327132a371537143717621732163212130321061a5a67575a321737632a13271327032a3715371a621732121303210 box27686_6_gram303_run0_eq (box27686_6_gram303_run32_eq)

def box27686_6_gram303 : Tree 12 := .close 58 0x76535362763263b9b39898b652739853867195409610617575a391436072763285715471a3714371503140317621732160215021213032106375617587a375a35273217376327132a371537143717621732163212130321061a5a67575a321737632a13271327032a3715371a621732121303210
private theorem box27686_6_gram303_checked : box27686_6_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram299_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram303_run (by decide +kernel)

def box27686_6_gram299 : Tree 12 := .split 63 0x2130321061a575a3a2732173a65376536352a37153717321632121303210957475a3527321736372a13271325471a371537173212130321075a3a273217343727132a37153719731423173212130321043a775a321737132a471a371537173212130321075a32173713273212130321021732130321021733270a3717031 1 10 (141276120188143) box27686_6_gram300 box27686_6_gram303
theorem box27686_6_gram299_checked : box27686_6_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram299_run box27686_6_gram299_left_eq box27686_6_gram299_right_eq box27686_6_gram300_checked box27686_6_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
