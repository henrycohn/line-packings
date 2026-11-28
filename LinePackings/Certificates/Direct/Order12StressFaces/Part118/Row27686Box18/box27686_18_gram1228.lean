module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1192_right.bind (run row27686Orientation.signs 32 0x76212130321021732130321061a52173a653765363525371321075a352732173537121306320321075a3217353719541213032102173607275a15471a371703192302130))).map Grid.toRows)
private def box27686_18_gram1228_run0 : Option (Grid 12) := box27686_18_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1228_run0_eq : (box27686_18_gram1192_right.bind (run row27686Orientation.signs 32 0x76212130321021732130321061a52173a653765363525371321075a352732173537121306320321075a3217353719541213032102173607275a15471a371703192302130)) = box27686_18_gram1228_run0 := by decide +kernel

private def box27686_18_gram1228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1228_run0.bind (run row27686Orientation.signs 2 0x76212130))).map Grid.toRows)
private def box27686_18_gram1228_run32 : Option (Grid 12) := box27686_18_gram1228_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1228_run32_eq : (box27686_18_gram1228_run0.bind (run row27686Orientation.signs 2 0x76212130)) = box27686_18_gram1228_run32 := by decide +kernel

private theorem box27686_18_gram1228_run : box27686_18_gram1192_right.bind (run row27686Orientation.signs 34 0x76212130321021732130321061a52173a653765363525371321075a352732173537121306320321075a3217353719541213032102173607275a15471a371703192302130) = box27686_18_gram1228_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x76212130321021732130321061a52173a653765363525371321075a352732173537121306320321075a3217353719541213032102173607275a15471a371703192302130 box27686_18_gram1228_run0_eq (box27686_18_gram1228_run32_eq)

private def box27686_18_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1228_run32 0 0 1 10 (138049435565157) false).map Grid.toRows)
private def box27686_18_gram1228_left : Option (Grid 12) := box27686_18_gram1228_leftRows.map Grid.ofRows
private theorem box27686_18_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1228_run32 0 0 1 10 (138049435565157) false = box27686_18_gram1228_left := by decide +kernel

private def box27686_18_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1228_run32 0 0 1 10 (138049435565157) true).map Grid.toRows)
private def box27686_18_gram1228_right : Option (Grid 12) := box27686_18_gram1228_rightRows.map Grid.ofRows
private theorem box27686_18_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1228_run32 0 0 1 10 (138049435565157) true = box27686_18_gram1228_right := by decide +kernel

private def box27686_18_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1228_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_18_gram1229_run0 : Option (Grid 12) := box27686_18_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1229_run0_eq : (box27686_18_gram1228_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_18_gram1229_run0 := by decide +kernel

private theorem box27686_18_gram1229_run : box27686_18_gram1228_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_18_gram1229_run0 :=
  box27686_18_gram1229_run0_eq

private def box27686_18_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1229_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1229_left : Option (Grid 12) := box27686_18_gram1229_leftRows.map Grid.ofRows
private theorem box27686_18_gram1229_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1229_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1229_left := by decide +kernel

private def box27686_18_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1229_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1229_right : Option (Grid 12) := box27686_18_gram1229_rightRows.map Grid.ofRows
private theorem box27686_18_gram1229_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1229_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1229_right := by decide +kernel

private def box27686_18_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1229_left.bind (run row27686Orientation.signs 32 0x61a587a3b193a273217391436072763271326471a371437170314031a621762163212130321043a761a5a27321737132a471a3714371a62121303210a2732173713270322130321043a721732130321021303210617521737132a371))).map Grid.toRows)
private def box27686_18_gram1230_run0 : Option (Grid 12) := box27686_18_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1230_run0_eq : (box27686_18_gram1229_left.bind (run row27686Orientation.signs 32 0x61a587a3b193a273217391436072763271326471a371437170314031a621762163212130321043a761a5a27321737132a471a3714371a62121303210a2732173713270322130321043a721732130321021303210617521737132a371)) = box27686_18_gram1230_run0 := by decide +kernel

private def box27686_18_gram1230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1230_run0.bind (run row27686Orientation.signs 14 0x61a587a3b193a273217391436072763271326471a371437170314031))).map Grid.toRows)
private def box27686_18_gram1230_run32 : Option (Grid 12) := box27686_18_gram1230_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1230_run32_eq : (box27686_18_gram1230_run0.bind (run row27686Orientation.signs 14 0x61a587a3b193a273217391436072763271326471a371437170314031)) = box27686_18_gram1230_run32 := by decide +kernel

private theorem box27686_18_gram1230_run : box27686_18_gram1229_left.bind (run row27686Orientation.signs 46 0x61a587a3b193a273217391436072763271326471a371437170314031a621762163212130321043a761a5a27321737132a471a3714371a62121303210a2732173713270322130321043a721732130321021303210617521737132a371) = box27686_18_gram1230_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a587a3b193a273217391436072763271326471a371437170314031a621762163212130321043a761a5a27321737132a471a3714371a62121303210a2732173713270322130321043a721732130321021303210617521737132a371 box27686_18_gram1230_run0_eq (box27686_18_gram1230_run32_eq)

private def box27686_18_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1230_run32 0 0 1 10 (126678450561650) false).map Grid.toRows)
private def box27686_18_gram1230_left : Option (Grid 12) := box27686_18_gram1230_leftRows.map Grid.ofRows
private theorem box27686_18_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1230_run32 0 0 1 10 (126678450561650) false = box27686_18_gram1230_left := by decide +kernel

private def box27686_18_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1230_run32 0 0 1 10 (126678450561650) true).map Grid.toRows)
private def box27686_18_gram1230_right : Option (Grid 12) := box27686_18_gram1230_rightRows.map Grid.ofRows
private theorem box27686_18_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1230_run32 0 0 1 10 (126678450561650) true = box27686_18_gram1230_right := by decide +kernel

private def box27686_18_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1230_left.bind (run row27686Orientation.signs 32 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a27382738173807391436072b162763284326432b781647163718271826142314031a6217621a321602143a761a5b79487a3b783a2738273b16287a18671a4719731a621a3219140))).map Grid.toRows)
private def box27686_18_gram1231_run0 : Option (Grid 12) := box27686_18_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1231_run0_eq : (box27686_18_gram1230_left.bind (run row27686Orientation.signs 32 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a27382738173807391436072b162763284326432b781647163718271826142314031a6217621a321602143a761a5b79487a3b783a2738273b16287a18671a4719731a621a3219140)) = box27686_18_gram1231_run0 := by decide +kernel

private def box27686_18_gram1231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1231_run0.bind (run row27686Orientation.signs 27 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a273827381738073))).map Grid.toRows)
private def box27686_18_gram1231_run32 : Option (Grid 12) := box27686_18_gram1231_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1231_run32_eq : (box27686_18_gram1231_run0.bind (run row27686Orientation.signs 27 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a273827381738073)) = box27686_18_gram1231_run32 := by decide +kernel

private theorem box27686_18_gram1231_run : box27686_18_gram1230_left.bind (run row27686Orientation.signs 59 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a27382738173807391436072b162763284326432b781647163718271826142314031a6217621a321602143a761a5b79487a3b783a2738273b16287a18671a4719731a621a3219140) = box27686_18_gram1231_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a27382738173807391436072b162763284326432b781647163718271826142314031a6217621a321602143a761a5b79487a3b783a2738273b16287a18671a4719731a621a3219140 box27686_18_gram1231_run0_eq (box27686_18_gram1231_run32_eq)

def box27686_18_gram1231 : Tree 12 := .close 59 0x6031602163b996b861b8b39898b681b661a5b1939143b381a621862198409640914084a743a7b17661a582a3b193a27382738173807391436072b162763284326432b781647163718271826142314031a6217621a321602143a761a5b79487a3b783a2738273b16287a18671a4719731a621a3219140
private theorem box27686_18_gram1231_checked : box27686_18_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1230_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1231_run (by decide +kernel)

private def box27686_18_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1230_right.bind (run row27686Orientation.signs 32 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a62163216021649096409540914061a5647575a385737632637153714031a621602150216490964043a761a5647587a3b783a273643287a175a154a1a471a37142314031a6216021))).map Grid.toRows)
private def box27686_18_gram1232_run0 : Option (Grid 12) := box27686_18_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1232_run0_eq : (box27686_18_gram1230_right.bind (run row27686Orientation.signs 32 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a62163216021649096409540914061a5647575a385737632637153714031a621602150216490964043a761a5647587a3b783a273643287a175a154a1a471a37142314031a6216021)) = box27686_18_gram1232_run0 := by decide +kernel

private def box27686_18_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1232_run0.bind (run row27686Orientation.signs 25 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a621632160216490))).map Grid.toRows)
private def box27686_18_gram1232_run32 : Option (Grid 12) := box27686_18_gram1232_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1232_run32_eq : (box27686_18_gram1232_run0.bind (run row27686Orientation.signs 25 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a621632160216490)) = box27686_18_gram1232_run32 := by decide +kernel

private theorem box27686_18_gram1232_run : box27686_18_gram1230_right.bind (run row27686Orientation.signs 57 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a62163216021649096409540914061a5647575a385737632637153714031a621602150216490964043a761a5647587a3b783a273643287a175a154a1a471a37142314031a6216021) = box27686_18_gram1232_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a62163216021649096409540914061a5647575a385737632637153714031a621602150216490964043a761a5647587a3b783a273643287a175a154a1a471a37142314031a6216021 box27686_18_gram1232_run0_eq (box27686_18_gram1232_run32_eq)

def box27686_18_gram1232 : Tree 12 := .close 57 0x6321613063b9b37661a5b781a621964063b9b39898b6b17661a56475b79498539543b162763286719731a62163216021649096409540914061a5647575a385737632637153714031a621602150216490964043a761a5647587a3b783a273643287a175a154a1a471a37142314031a6216021
private theorem box27686_18_gram1232_checked : box27686_18_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1230_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1232_run (by decide +kernel)

def box27686_18_gram1230 : Tree 12 := .split 46 0x61a587a3b193a273217391436072763271326471a371437170314031a621762163212130321043a761a5a27321737132a471a3714371a62121303210a2732173713270322130321043a721732130321021303210617521737132a371 1 10 (126678450561650) box27686_18_gram1231 box27686_18_gram1232
private theorem box27686_18_gram1230_checked : box27686_18_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1229_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1230_run box27686_18_gram1230_left_eq box27686_18_gram1230_right_eq box27686_18_gram1231_checked box27686_18_gram1232_checked

private def box27686_18_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1229_right.bind (run row27686Orientation.signs 4 0x2130321043a72173))).map Grid.toRows)
private def box27686_18_gram1233_run0 : Option (Grid 12) := box27686_18_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1233_run0_eq : (box27686_18_gram1229_right.bind (run row27686Orientation.signs 4 0x2130321043a72173)) = box27686_18_gram1233_run0 := by decide +kernel

private theorem box27686_18_gram1233_run : box27686_18_gram1229_right.bind (run row27686Orientation.signs 4 0x2130321043a72173) = box27686_18_gram1233_run0 :=
  box27686_18_gram1233_run0_eq

private def box27686_18_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1233_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1233_left : Option (Grid 12) := box27686_18_gram1233_leftRows.map Grid.ofRows
private theorem box27686_18_gram1233_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1233_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1233_left := by decide +kernel

private def box27686_18_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1233_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1233_right : Option (Grid 12) := box27686_18_gram1233_rightRows.map Grid.ofRows
private theorem box27686_18_gram1233_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1233_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1233_right := by decide +kernel

private def box27686_18_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1233_left.bind (run row27686Orientation.signs 11 0xb7949731914061a54031a62187a3a2739143a3714371))).map Grid.toRows)
private def box27686_18_gram1234_run0 : Option (Grid 12) := box27686_18_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1234_run0_eq : (box27686_18_gram1233_left.bind (run row27686Orientation.signs 11 0xb7949731914061a54031a62187a3a2739143a3714371)) = box27686_18_gram1234_run0 := by decide +kernel

private theorem box27686_18_gram1234_run : box27686_18_gram1233_left.bind (run row27686Orientation.signs 11 0xb7949731914061a54031a62187a3a2739143a3714371) = box27686_18_gram1234_run0 :=
  box27686_18_gram1234_run0_eq

private def box27686_18_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1234_run0 0 0 1 10 (126678450561650) false).map Grid.toRows)
private def box27686_18_gram1234_left : Option (Grid 12) := box27686_18_gram1234_leftRows.map Grid.ofRows
private theorem box27686_18_gram1234_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1234_run0 0 0 1 10 (126678450561650) false = box27686_18_gram1234_left := by decide +kernel

private def box27686_18_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1234_run0 0 0 1 10 (126678450561650) true).map Grid.toRows)
private def box27686_18_gram1234_right : Option (Grid 12) := box27686_18_gram1234_rightRows.map Grid.ofRows
private theorem box27686_18_gram1234_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1234_run0 0 0 1 10 (126678450561650) true = box27686_18_gram1234_right := by decide +kernel

private def box27686_18_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1234_left.bind (run row27686Orientation.signs 28 0x6431649063b996b8b39898b661a596716471a621862176216021984084a761a587a382a380a3a2738273a073807387a1a471a371a621a021))).map Grid.toRows)
private def box27686_18_gram1235_run0 : Option (Grid 12) := box27686_18_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1235_run0_eq : (box27686_18_gram1234_left.bind (run row27686Orientation.signs 28 0x6431649063b996b8b39898b661a596716471a621862176216021984084a761a587a382a380a3a2738273a073807387a1a471a371a621a021)) = box27686_18_gram1235_run0 := by decide +kernel

private theorem box27686_18_gram1235_run : box27686_18_gram1234_left.bind (run row27686Orientation.signs 28 0x6431649063b996b8b39898b661a596716471a621862176216021984084a761a587a382a380a3a2738273a073807387a1a471a371a621a021) = box27686_18_gram1235_run0 :=
  box27686_18_gram1235_run0_eq

def box27686_18_gram1235 : Tree 12 := .close 28 0x6431649063b996b8b39898b661a596716471a621862176216021984084a761a587a382a380a3a2738273a073807387a1a471a371a621a021
private theorem box27686_18_gram1235_checked : box27686_18_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1234_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1235_run (by decide +kernel)

private def box27686_18_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1234_right.bind (run row27686Orientation.signs 8 0x61a55371a621a27387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1236_run0 : Option (Grid 12) := box27686_18_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1236_run0_eq : (box27686_18_gram1234_right.bind (run row27686Orientation.signs 8 0x61a55371a621a27387a175a1a471a371)) = box27686_18_gram1236_run0 := by decide +kernel

private theorem box27686_18_gram1236_run : box27686_18_gram1234_right.bind (run row27686Orientation.signs 8 0x61a55371a621a27387a175a1a471a371) = box27686_18_gram1236_run0 :=
  box27686_18_gram1236_run0_eq

private def box27686_18_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1236_run0 0 0 3 7 (34619073991707) false).map Grid.toRows)
private def box27686_18_gram1236_left : Option (Grid 12) := box27686_18_gram1236_leftRows.map Grid.ofRows
private theorem box27686_18_gram1236_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1236_run0 0 0 3 7 (34619073991707) false = box27686_18_gram1236_left := by decide +kernel

private def box27686_18_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1236_run0 0 0 3 7 (34619073991707) true).map Grid.toRows)
private def box27686_18_gram1236_right : Option (Grid 12) := box27686_18_gram1236_rightRows.map Grid.ofRows
private theorem box27686_18_gram1236_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1236_run0 0 0 3 7 (34619073991707) true = box27686_18_gram1236_right := by decide +kernel

private def box27686_18_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1236_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b7838673b16263b9b39898b6b2966375617575a398539543967186718571547153719731762192a095402130321043a7b794a97487a32173a07350739143a371437197317031))).map Grid.toRows)
private def box27686_18_gram1237_run0 : Option (Grid 12) := box27686_18_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1237_run0_eq : (box27686_18_gram1236_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b7838673b16263b9b39898b6b2966375617575a398539543967186718571547153719731762192a095402130321043a7b794a97487a32173a07350739143a371437197317031)) = box27686_18_gram1237_run0 := by decide +kernel

private def box27686_18_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1237_run0.bind (run row27686Orientation.signs 6 0x81b6b176b193b7838673b162))).map Grid.toRows)
private def box27686_18_gram1237_run32 : Option (Grid 12) := box27686_18_gram1237_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1237_run32_eq : (box27686_18_gram1237_run0.bind (run row27686Orientation.signs 6 0x81b6b176b193b7838673b162)) = box27686_18_gram1237_run32 := by decide +kernel

private theorem box27686_18_gram1237_run : box27686_18_gram1236_left.bind (run row27686Orientation.signs 38 0x81b6b176b193b7838673b16263b9b39898b6b2966375617575a398539543967186718571547153719731762192a095402130321043a7b794a97487a32173a07350739143a371437197317031) = box27686_18_gram1237_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81b6b176b193b7838673b16263b9b39898b6b2966375617575a398539543967186718571547153719731762192a095402130321043a7b794a97487a32173a07350739143a371437197317031 box27686_18_gram1237_run0_eq (box27686_18_gram1237_run32_eq)

def box27686_18_gram1237 : Tree 12 := .close 38 0x81b6b176b193b7838673b16263b9b39898b6b2966375617575a398539543967186718571547153719731762192a095402130321043a7b794a97487a32173a07350739143a371437197317031
private theorem box27686_18_gram1237_checked : box27686_18_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1236_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1237_run (by decide +kernel)

private def box27686_18_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1236_right.bind (run row27686Orientation.signs 32 0xb176617575a3b193b7837653a38287327632b78163718261914086b963b9b39898b6b193827381739143b1629671867197314031762198402130321084a743a787a380a32173a07380739143a37143717031))).map Grid.toRows)
private def box27686_18_gram1238_run0 : Option (Grid 12) := box27686_18_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1238_run0_eq : (box27686_18_gram1236_right.bind (run row27686Orientation.signs 32 0xb176617575a3b193b7837653a38287327632b78163718261914086b963b9b39898b6b193827381739143b1629671867197314031762198402130321084a743a787a380a32173a07380739143a37143717031)) = box27686_18_gram1238_run0 := by decide +kernel

private def box27686_18_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1238_run0.bind (run row27686Orientation.signs 9 0xb176617575a3b193b7837653a38287327632))).map Grid.toRows)
private def box27686_18_gram1238_run32 : Option (Grid 12) := box27686_18_gram1238_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1238_run32_eq : (box27686_18_gram1238_run0.bind (run row27686Orientation.signs 9 0xb176617575a3b193b7837653a38287327632)) = box27686_18_gram1238_run32 := by decide +kernel

private theorem box27686_18_gram1238_run : box27686_18_gram1236_right.bind (run row27686Orientation.signs 41 0xb176617575a3b193b7837653a38287327632b78163718261914086b963b9b39898b6b193827381739143b1629671867197314031762198402130321084a743a787a380a32173a07380739143a37143717031) = box27686_18_gram1238_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb176617575a3b193b7837653a38287327632b78163718261914086b963b9b39898b6b193827381739143b1629671867197314031762198402130321084a743a787a380a32173a07380739143a37143717031 box27686_18_gram1238_run0_eq (box27686_18_gram1238_run32_eq)

def box27686_18_gram1238 : Tree 12 := .close 41 0xb176617575a3b193b7837653a38287327632b78163718261914086b963b9b39898b6b193827381739143b1629671867197314031762198402130321084a743a787a380a32173a07380739143a37143717031
private theorem box27686_18_gram1238_checked : box27686_18_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1236_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1238_run (by decide +kernel)

def box27686_18_gram1236 : Tree 12 := .split 8 0x61a55371a621a27387a175a1a471a371 3 7 (34619073991707) box27686_18_gram1237 box27686_18_gram1238
private theorem box27686_18_gram1236_checked : box27686_18_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1234_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1236_run box27686_18_gram1236_left_eq box27686_18_gram1236_right_eq box27686_18_gram1237_checked box27686_18_gram1238_checked

def box27686_18_gram1234 : Tree 12 := .split 11 0xb7949731914061a54031a62187a3a2739143a3714371 1 10 (126678450561650) box27686_18_gram1235 box27686_18_gram1236
private theorem box27686_18_gram1234_checked : box27686_18_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1233_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1234_run box27686_18_gram1234_left_eq box27686_18_gram1234_right_eq box27686_18_gram1235_checked box27686_18_gram1236_checked

private def box27686_18_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1233_right.bind (run row27686Orientation.signs 32 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175b79475a3b16253719731503176215021914021303210617575a3914353718271403176212130321043a787a375a3b7835273217387a175a15471a37153714371))).map Grid.toRows)
private def box27686_18_gram1239_run0 : Option (Grid 12) := box27686_18_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1239_run0_eq : (box27686_18_gram1233_right.bind (run row27686Orientation.signs 32 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175b79475a3b16253719731503176215021914021303210617575a3914353718271403176212130321043a787a375a3b7835273217387a175a15471a37153714371)) = box27686_18_gram1239_run0 := by decide +kernel

private def box27686_18_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1239_run0.bind (run row27686Orientation.signs 27 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175))).map Grid.toRows)
private def box27686_18_gram1239_run32 : Option (Grid 12) := box27686_18_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1239_run32_eq : (box27686_18_gram1239_run0.bind (run row27686Orientation.signs 27 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175)) = box27686_18_gram1239_run32 := by decide +kernel

private theorem box27686_18_gram1239_run : box27686_18_gram1233_right.bind (run row27686Orientation.signs 59 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175b79475a3b16253719731503176215021914021303210617575a3914353718271403176212130321043a787a375a3b7835273217387a175a15471a37153714371) = box27686_18_gram1239_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175b79475a3b16253719731503176215021914021303210617575a3914353718271403176212130321043a787a375a3b7835273217387a175a15471a37153714371 box27686_18_gram1239_run0_eq (box27686_18_gram1239_run32_eq)

def box27686_18_gram1239 : Tree 12 := .close 59 0x21b6b1766175b265b593b193b783b283827352739543b781b571b371537182617621b193b783b3818671954021303210b176b1756175b79475a3b16253719731503176215021914021303210617575a3914353718271403176212130321043a787a375a3b7835273217387a175a15471a37153714371
private theorem box27686_18_gram1239_checked : box27686_18_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1233_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1239_run (by decide +kernel)

def box27686_18_gram1233 : Tree 12 := .split 4 0x2130321043a72173 1 7 (-34816164198943) box27686_18_gram1234 box27686_18_gram1239
private theorem box27686_18_gram1233_checked : box27686_18_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1229_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1233_run box27686_18_gram1233_left_eq box27686_18_gram1233_right_eq box27686_18_gram1234_checked box27686_18_gram1239_checked

def box27686_18_gram1229 : Tree 12 := .split 2 0x54a1a471 3 7 (28664644672305) box27686_18_gram1230 box27686_18_gram1233
private theorem box27686_18_gram1229_checked : box27686_18_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1228_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1229_run box27686_18_gram1229_left_eq box27686_18_gram1229_right_eq box27686_18_gram1230_checked box27686_18_gram1233_checked

private def box27686_18_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1228_right.bind (run row27686Orientation.signs 3 0xa97454a1a471))).map Grid.toRows)
private def box27686_18_gram1240_run0 : Option (Grid 12) := box27686_18_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1240_run0_eq : (box27686_18_gram1228_right.bind (run row27686Orientation.signs 3 0xa97454a1a471)) = box27686_18_gram1240_run0 := by decide +kernel

private theorem box27686_18_gram1240_run : box27686_18_gram1228_right.bind (run row27686Orientation.signs 3 0xa97454a1a471) = box27686_18_gram1240_run0 :=
  box27686_18_gram1240_run0_eq

private def box27686_18_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1240_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1240_left : Option (Grid 12) := box27686_18_gram1240_leftRows.map Grid.ofRows
private theorem box27686_18_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1240_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1240_left := by decide +kernel

private def box27686_18_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1240_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1240_right : Option (Grid 12) := box27686_18_gram1240_rightRows.map Grid.ofRows
private theorem box27686_18_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1240_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1240_right := by decide +kernel

private def box27686_18_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1240_left.bind (run row27686Orientation.signs 32 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a9409840964091402130321084a764756375617575a36072713287a164a153714031a621762164212130321043a7617587a375a380a3a273a1732173a0737032a37153717031))).map Grid.toRows)
private def box27686_18_gram1241_run0 : Option (Grid 12) := box27686_18_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1241_run0_eq : (box27686_18_gram1240_left.bind (run row27686Orientation.signs 32 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a9409840964091402130321084a764756375617575a36072713287a164a153714031a621762164212130321043a7617587a375a380a3a273a1732173a0737032a37153717031)) = box27686_18_gram1241_run0 := by decide +kernel

private def box27686_18_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1241_run0.bind (run row27686Orientation.signs 32 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a94098409640))).map Grid.toRows)
private def box27686_18_gram1241_run32 : Option (Grid 12) := box27686_18_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1241_run32_eq : (box27686_18_gram1241_run0.bind (run row27686Orientation.signs 32 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a94098409640)) = box27686_18_gram1241_run32 := by decide +kernel

private def box27686_18_gram1241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1241_run32.bind (run row27686Orientation.signs 10 0x63b9b376b37575a3b783763287a1b781b571a371))).map Grid.toRows)
private def box27686_18_gram1241_run64 : Option (Grid 12) := box27686_18_gram1241_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1241_run64_eq : (box27686_18_gram1241_run32.bind (run row27686Orientation.signs 10 0x63b9b376b37575a3b783763287a1b781b571a371)) = box27686_18_gram1241_run64 := by decide +kernel

private theorem box27686_18_gram1241_run : box27686_18_gram1240_left.bind (run row27686Orientation.signs 74 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a9409840964091402130321084a764756375617575a36072713287a164a153714031a621762164212130321043a7617587a375a380a3a273a1732173a0737032a37153717031) = box27686_18_gram1241_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a9409840964091402130321084a764756375617575a36072713287a164a153714031a621762164212130321043a7617587a375a380a3a273a1732173a0737032a37153717031 box27686_18_gram1241_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a94098409640 box27686_18_gram1241_run32_eq (box27686_18_gram1241_run64_eq))

def box27686_18_gram1241 : Tree 12 := .close 74 0x63b9b376b37575a3b783763287a1b781b571a371537176212130321063b9b39898b6b17663756175b79487a396a375a3b193b7839143b1627632a13271328671a371537143719731a62176216321a9409840964091402130321084a764756375617575a36072713287a164a153714031a621762164212130321043a7617587a375a380a3a273a1732173a0737032a37153717031
private theorem box27686_18_gram1241_checked : box27686_18_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1240_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1241_run (by decide +kernel)

private def box27686_18_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1240_right.bind (run row27686Orientation.signs 18 0x91402130321075a3703282a153716451a03140312130321043a7617587a375a32173a371))).map Grid.toRows)
private def box27686_18_gram1242_run0 : Option (Grid 12) := box27686_18_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1242_run0_eq : (box27686_18_gram1240_right.bind (run row27686Orientation.signs 18 0x91402130321075a3703282a153716451a03140312130321043a7617587a375a32173a371)) = box27686_18_gram1242_run0 := by decide +kernel

private theorem box27686_18_gram1242_run : box27686_18_gram1240_right.bind (run row27686Orientation.signs 18 0x91402130321075a3703282a153716451a03140312130321043a7617587a375a32173a371) = box27686_18_gram1242_run0 :=
  box27686_18_gram1242_run0_eq

private def box27686_18_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1242_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1242_left : Option (Grid 12) := box27686_18_gram1242_leftRows.map Grid.ofRows
private theorem box27686_18_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1242_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1242_left := by decide +kernel

private def box27686_18_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1242_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1242_right : Option (Grid 12) := box27686_18_gram1242_rightRows.map Grid.ofRows
private theorem box27686_18_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1242_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1242_right := by decide +kernel

private def box27686_18_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1242_left.bind (run row27686Orientation.signs 32 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a36493857382735273507396716471547163715371a0519731403176216021a94063756175b794957487a375a3a27350739143a072a37153714371973170317621))).map Grid.toRows)
private def box27686_18_gram1243_run0 : Option (Grid 12) := box27686_18_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1243_run0_eq : (box27686_18_gram1242_left.bind (run row27686Orientation.signs 32 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a36493857382735273507396716471547163715371a0519731403176216021a94063756175b794957487a375a3a27350739143a072a37153714371973170317621)) = box27686_18_gram1243_run0 := by decide +kernel

private def box27686_18_gram1243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1243_run0.bind (run row27686Orientation.signs 32 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a3))).map Grid.toRows)
private def box27686_18_gram1243_run32 : Option (Grid 12) := box27686_18_gram1243_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1243_run32_eq : (box27686_18_gram1243_run0.bind (run row27686Orientation.signs 32 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a3)) = box27686_18_gram1243_run32 := by decide +kernel

private def box27686_18_gram1243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1243_run32.bind (run row27686Orientation.signs 5 0xb176b764b493b193b781))).map Grid.toRows)
private def box27686_18_gram1243_run64 : Option (Grid 12) := box27686_18_gram1243_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1243_run64_eq : (box27686_18_gram1243_run32.bind (run row27686Orientation.signs 5 0xb176b764b493b193b781)) = box27686_18_gram1243_run64 := by decide +kernel

private theorem box27686_18_gram1243_run : box27686_18_gram1242_left.bind (run row27686Orientation.signs 69 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a36493857382735273507396716471547163715371a0519731403176216021a94063756175b794957487a375a3a27350739143a072a37153714371973170317621) = box27686_18_gram1243_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a36493857382735273507396716471547163715371a0519731403176216021a94063756175b794957487a375a3a27350739143a072a37153714371973170317621 box27686_18_gram1243_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a3 box27686_18_gram1243_run32_eq (box27686_18_gram1243_run64_eq))

def box27686_18_gram1243 : Tree 12 := .close 69 0xb176b764b493b193b781b371b176b193b162b781b39898b6b29692a3b193b783b162a9409640b39898b6b296617575a392a390a3985395436052a051503186216490a9409640647590a36493857382735273507396716471547163715371a0519731403176216021a94063756175b794957487a375a3a27350739143a072a37153714371973170317621
private theorem box27686_18_gram1243_checked : box27686_18_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1242_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1243_run (by decide +kernel)

private def box27686_18_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1242_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_18_gram1244_run0 : Option (Grid 12) := box27686_18_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1244_run0_eq : (box27686_18_gram1242_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621)) = box27686_18_gram1244_run0 := by decide +kernel

private def box27686_18_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1244_run0.bind (run row27686Orientation.signs 4 0x63b8b39898b66375))).map Grid.toRows)
private def box27686_18_gram1244_run32 : Option (Grid 12) := box27686_18_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1244_run32_eq : (box27686_18_gram1244_run0.bind (run row27686Orientation.signs 4 0x63b8b39898b66375)) = box27686_18_gram1244_run32 := by decide +kernel

private theorem box27686_18_gram1244_run : box27686_18_gram1242_right.bind (run row27686Orientation.signs 36 0x63b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621) = box27686_18_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621 box27686_18_gram1244_run0_eq (box27686_18_gram1244_run32_eq)

def box27686_18_gram1244 : Tree 12 := .close 36 0x63b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621
private theorem box27686_18_gram1244_checked : box27686_18_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1244_run (by decide +kernel)

def box27686_18_gram1242 : Tree 12 := .split 18 0x91402130321075a3703282a153716451a03140312130321043a7617587a375a32173a371 1 7 (-34816164198943) box27686_18_gram1243 box27686_18_gram1244
private theorem box27686_18_gram1242_checked : box27686_18_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1240_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1242_run box27686_18_gram1242_left_eq box27686_18_gram1242_right_eq box27686_18_gram1243_checked box27686_18_gram1244_checked

def box27686_18_gram1240 : Tree 12 := .split 3 0xa97454a1a471 3 7 (28664644672305) box27686_18_gram1241 box27686_18_gram1242
private theorem box27686_18_gram1240_checked : box27686_18_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1228_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1240_run box27686_18_gram1240_left_eq box27686_18_gram1240_right_eq box27686_18_gram1241_checked box27686_18_gram1242_checked

def box27686_18_gram1228 : Tree 12 := .split 34 0x76212130321021732130321061a52173a653765363525371321075a352732173537121306320321075a3217353719541213032102173607275a15471a371703192302130 1 10 (138049435565157) box27686_18_gram1229 box27686_18_gram1240
theorem box27686_18_gram1228_checked : box27686_18_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1192_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1228_run box27686_18_gram1228_left_eq box27686_18_gram1228_right_eq box27686_18_gram1229_checked box27686_18_gram1240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
