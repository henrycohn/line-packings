module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram435_right.bind (run row27686Orientation.signs 32 0xa65363523210a2735273217321306320321075a32173a953605273a15371503195402130321075a352a350a3a2735273a1732173a073507354a173a15471a37153719541a0312130321075a371a3a173217354a173a1a4715471a37121303210))).map Grid.toRows)
private def box27686_14_gram451_run0 : Option (Grid 12) := box27686_14_gram451_run0Rows.map Grid.ofRows
private theorem box27686_14_gram451_run0_eq : (box27686_14_gram435_right.bind (run row27686Orientation.signs 32 0xa65363523210a2735273217321306320321075a32173a953605273a15371503195402130321075a352a350a3a2735273a1732173a073507354a173a15471a37153719541a0312130321075a371a3a173217354a173a1a4715471a37121303210)) = box27686_14_gram451_run0 := by decide +kernel

private def box27686_14_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram451_run0.bind (run row27686Orientation.signs 16 0xa65363523210a2735273217321306320321075a32173a953605273a153715031))).map Grid.toRows)
private def box27686_14_gram451_run32 : Option (Grid 12) := box27686_14_gram451_run32Rows.map Grid.ofRows
private theorem box27686_14_gram451_run32_eq : (box27686_14_gram451_run0.bind (run row27686Orientation.signs 16 0xa65363523210a2735273217321306320321075a32173a953605273a153715031)) = box27686_14_gram451_run32 := by decide +kernel

private theorem box27686_14_gram451_run : box27686_14_gram435_right.bind (run row27686Orientation.signs 48 0xa65363523210a2735273217321306320321075a32173a953605273a15371503195402130321075a352a350a3a2735273a1732173a073507354a173a15471a37153719541a0312130321075a371a3a173217354a173a1a4715471a37121303210) = box27686_14_gram451_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa65363523210a2735273217321306320321075a32173a953605273a15371503195402130321075a352a350a3a2735273a1732173a073507354a173a15471a37153719541a0312130321075a371a3a173217354a173a1a4715471a37121303210 box27686_14_gram451_run0_eq (box27686_14_gram451_run32_eq)

private def box27686_14_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram451_run32 0 0 3 7 (-5424953172723) false).map Grid.toRows)
private def box27686_14_gram451_left : Option (Grid 12) := box27686_14_gram451_leftRows.map Grid.ofRows
private theorem box27686_14_gram451_left_eq : splitChild? row27686Orientation.signs box27686_14_gram451_run32 0 0 3 7 (-5424953172723) false = box27686_14_gram451_left := by decide +kernel

private def box27686_14_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram451_run32 0 0 3 7 (-5424953172723) true).map Grid.toRows)
private def box27686_14_gram451_right : Option (Grid 12) := box27686_14_gram451_rightRows.map Grid.ofRows
private theorem box27686_14_gram451_right_eq : splitChild? row27686Orientation.signs box27686_14_gram451_run32 0 0 3 7 (-5424953172723) true = box27686_14_gram451_right := by decide +kernel

private def box27686_14_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram451_left.bind (run row27686Orientation.signs 32 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a0726072605276326432703273a1a4715471a3715371437142714231a03170315031403176216321a9402130321061a5437575a352a371a3a273a1732173a07376a2a3715371))).map Grid.toRows)
private def box27686_14_gram452_run0 : Option (Grid 12) := box27686_14_gram452_run0Rows.map Grid.ofRows
private theorem box27686_14_gram452_run0_eq : (box27686_14_gram451_left.bind (run row27686Orientation.signs 32 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a0726072605276326432703273a1a4715471a3715371437142714231a03170315031403176216321a9402130321061a5437575a352a371a3a273a1732173a07376a2a3715371)) = box27686_14_gram452_run0 := by decide +kernel

private def box27686_14_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram452_run0.bind (run row27686Orientation.signs 27 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a07260726052))).map Grid.toRows)
private def box27686_14_gram452_run32 : Option (Grid 12) := box27686_14_gram452_run32Rows.map Grid.ofRows
private theorem box27686_14_gram452_run32_eq : (box27686_14_gram452_run0.bind (run row27686Orientation.signs 27 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a07260726052)) = box27686_14_gram452_run32 := by decide +kernel

private theorem box27686_14_gram452_run : box27686_14_gram451_left.bind (run row27686Orientation.signs 59 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a0726072605276326432703273a1a4715471a3715371437142714231a03170315031403176216321a9402130321061a5437575a352a371a3a273a1732173a07376a2a3715371) = box27686_14_gram452_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a0726072605276326432703273a1a4715471a3715371437142714231a03170315031403176216321a9402130321061a5437575a352a371a3a273a1732173a07376a2a3715371 box27686_14_gram452_run0_eq (box27686_14_gram452_run32_eq)

def box27686_14_gram452 : Tree 12 := .close 59 0x9064605490a350a364936372607264715471a031503140317621a94021309610321064756375617575a390a321739143a0726072605276326432703273a1a4715471a3715371437142714231a03170315031403176216321a9402130321061a5437575a352a371a3a273a1732173a07376a2a3715371
private theorem box27686_14_gram452_checked : box27686_14_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram452_run (by decide +kernel)

private def box27686_14_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram451_right.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130321021734231a0314031a9402130321043a787a375a371a3a1732173a073a471a37153714371a031703140312130321043a775a371a3a17321737653a3712130))).map Grid.toRows)
private def box27686_14_gram453_run0 : Option (Grid 12) := box27686_14_gram453_run0Rows.map Grid.ofRows
private theorem box27686_14_gram453_run0_eq : (box27686_14_gram451_right.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130321021734231a0314031a9402130321043a787a375a371a3a1732173a073a471a37153714371a031703140312130321043a775a371a3a17321737653a3712130)) = box27686_14_gram453_run0 := by decide +kernel

private def box27686_14_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram453_run0.bind (run row27686Orientation.signs 14 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130))).map Grid.toRows)
private def box27686_14_gram453_run32 : Option (Grid 12) := box27686_14_gram453_run32Rows.map Grid.ofRows
private theorem box27686_14_gram453_run32_eq : (box27686_14_gram453_run0.bind (run row27686Orientation.signs 14 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130)) = box27686_14_gram453_run32 := by decide +kernel

private theorem box27686_14_gram453_run : box27686_14_gram451_right.bind (run row27686Orientation.signs 46 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130321021734231a0314031a9402130321043a787a375a371a3a1732173a073a471a37153714371a031703140312130321043a775a371a3a17321737653a3712130) = box27686_14_gram453_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130321021734231a0314031a9402130321043a787a375a371a3a1732173a073a471a37153714371a031703140312130321043a775a371a3a17321737653a3712130 box27686_14_gram453_run0_eq (box27686_14_gram453_run32_eq)

private def box27686_14_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram453_run32 0 0 1 7 (-52051144306950) false).map Grid.toRows)
private def box27686_14_gram453_left : Option (Grid 12) := box27686_14_gram453_leftRows.map Grid.ofRows
private theorem box27686_14_gram453_left_eq : splitChild? row27686Orientation.signs box27686_14_gram453_run32 0 0 1 7 (-52051144306950) false = box27686_14_gram453_left := by decide +kernel

private def box27686_14_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram453_run32 0 0 1 7 (-52051144306950) true).map Grid.toRows)
private def box27686_14_gram453_right : Option (Grid 12) := box27686_14_gram453_rightRows.map Grid.ofRows
private theorem box27686_14_gram453_right_eq : splitChild? row27686Orientation.signs box27686_14_gram453_run32 0 0 1 7 (-52051144306950) true = box27686_14_gram453_right := by decide +kernel

private def box27686_14_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram453_left.bind (run row27686Orientation.signs 32 0xa940961090a36052763264515031a94061a5637582735273914360727632a47154715371a0314031a62143a7637587a375a3a273a173a0736372a471a3715371437170317621))).map Grid.toRows)
private def box27686_14_gram454_run0 : Option (Grid 12) := box27686_14_gram454_run0Rows.map Grid.ofRows
private theorem box27686_14_gram454_run0_eq : (box27686_14_gram453_left.bind (run row27686Orientation.signs 32 0xa940961090a36052763264515031a94061a5637582735273914360727632a47154715371a0314031a62143a7637587a375a3a273a173a0736372a471a3715371437170317621)) = box27686_14_gram454_run0 := by decide +kernel

private def box27686_14_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram454_run0.bind (run row27686Orientation.signs 3 0xa940961090a3))).map Grid.toRows)
private def box27686_14_gram454_run32 : Option (Grid 12) := box27686_14_gram454_run32Rows.map Grid.ofRows
private theorem box27686_14_gram454_run32_eq : (box27686_14_gram454_run0.bind (run row27686Orientation.signs 3 0xa940961090a3)) = box27686_14_gram454_run32 := by decide +kernel

private theorem box27686_14_gram454_run : box27686_14_gram453_left.bind (run row27686Orientation.signs 35 0xa940961090a36052763264515031a94061a5637582735273914360727632a47154715371a0314031a62143a7637587a375a3a273a173a0736372a471a3715371437170317621) = box27686_14_gram454_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa940961090a36052763264515031a94061a5637582735273914360727632a47154715371a0314031a62143a7637587a375a3a273a173a0736372a471a3715371437170317621 box27686_14_gram454_run0_eq (box27686_14_gram454_run32_eq)

private def box27686_14_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram454_run32 0 0 1 10 (157301393922458) false).map Grid.toRows)
private def box27686_14_gram454_left : Option (Grid 12) := box27686_14_gram454_leftRows.map Grid.ofRows
private theorem box27686_14_gram454_left_eq : splitChild? row27686Orientation.signs box27686_14_gram454_run32 0 0 1 10 (157301393922458) false = box27686_14_gram454_left := by decide +kernel

private def box27686_14_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram454_run32 0 0 1 10 (157301393922458) true).map Grid.toRows)
private def box27686_14_gram454_right : Option (Grid 12) := box27686_14_gram454_rightRows.map Grid.ofRows
private theorem box27686_14_gram454_right_eq : splitChild? row27686Orientation.signs box27686_14_gram454_run32 0 0 1 10 (157301393922458) true = box27686_14_gram454_right := by decide +kernel

private def box27686_14_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram454_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840961086b998b661a5609490a3a693914384716471a0514031862163216021a9409840961084a743a761a590a380a350a3807387a182a1a471a031a621))).map Grid.toRows)
private def box27686_14_gram455_run0 : Option (Grid 12) := box27686_14_gram455_run0Rows.map Grid.ofRows
private theorem box27686_14_gram455_run0_eq : (box27686_14_gram454_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840961086b998b661a5609490a3a693914384716471a0514031862163216021a9409840961084a743a761a590a380a350a3807387a182a1a471a031a621)) = box27686_14_gram455_run0 := by decide +kernel

private def box27686_14_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram455_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b68621))).map Grid.toRows)
private def box27686_14_gram455_run32 : Option (Grid 12) := box27686_14_gram455_run32Rows.map Grid.ofRows
private theorem box27686_14_gram455_run32_eq : (box27686_14_gram455_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b68621)) = box27686_14_gram455_run32 := by decide +kernel

private theorem box27686_14_gram455_run : box27686_14_gram454_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6862163219840961086b998b661a5609490a3a693914384716471a0514031862163216021a9409840961084a743a761a590a380a350a3807387a182a1a471a031a621) = box27686_14_gram455_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6862163219840961086b998b661a5609490a3a693914384716471a0514031862163216021a9409840961084a743a761a590a380a350a3807387a182a1a471a031a621 box27686_14_gram455_run0_eq (box27686_14_gram455_run32_eq)

def box27686_14_gram455 : Tree 12 := .close 37 0x63b996b8b39898b6862163219840961086b998b661a5609490a3a693914384716471a0514031862163216021a9409840961084a743a761a590a380a350a3807387a182a1a471a031a621
private theorem box27686_14_gram455_checked : box27686_14_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram455_run (by decide +kernel)

private def box27686_14_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram454_right.bind (run row27686Orientation.signs 11 0x7653763263b9b375b79497a375a3b78387a173a1a371))).map Grid.toRows)
private def box27686_14_gram456_run0 : Option (Grid 12) := box27686_14_gram456_run0Rows.map Grid.ofRows
private theorem box27686_14_gram456_run0_eq : (box27686_14_gram454_right.bind (run row27686Orientation.signs 11 0x7653763263b9b375b79497a375a3b78387a173a1a371)) = box27686_14_gram456_run0 := by decide +kernel

private theorem box27686_14_gram456_run : box27686_14_gram454_right.bind (run row27686Orientation.signs 11 0x7653763263b9b375b79497a375a3b78387a173a1a371) = box27686_14_gram456_run0 :=
  box27686_14_gram456_run0_eq

def box27686_14_gram456 : Tree 12 := .close 11 0x7653763263b9b375b79497a375a3b78387a173a1a371
private theorem box27686_14_gram456_checked : box27686_14_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram456_run (by decide +kernel)

def box27686_14_gram454 : Tree 12 := .split 35 0xa940961090a36052763264515031a94061a5637582735273914360727632a47154715371a0314031a62143a7637587a375a3a273a173a0736372a471a3715371437170317621 1 10 (157301393922458) box27686_14_gram455 box27686_14_gram456
private theorem box27686_14_gram454_checked : box27686_14_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram454_run box27686_14_gram454_left_eq box27686_14_gram454_right_eq box27686_14_gram455_checked box27686_14_gram456_checked

private def box27686_14_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram453_right.bind (run row27686Orientation.signs 32 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a3715371437176217321a94021309610321063b843a76475b3756375617575a371a390a3b7832173a07391436072b7627632643287a18671a4715471a37163715371437170317621))).map Grid.toRows)
private def box27686_14_gram457_run0 : Option (Grid 12) := box27686_14_gram457_run0Rows.map Grid.ofRows
private theorem box27686_14_gram457_run0_eq : (box27686_14_gram453_right.bind (run row27686Orientation.signs 32 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a3715371437176217321a94021309610321063b843a76475b3756375617575a371a390a3b7832173a07391436072b7627632643287a18671a4715471a37163715371437170317621)) = box27686_14_gram457_run0 := by decide +kernel

private def box27686_14_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram457_run0.bind (run row27686Orientation.signs 20 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a371537143717621))).map Grid.toRows)
private def box27686_14_gram457_run32 : Option (Grid 12) := box27686_14_gram457_run32Rows.map Grid.ofRows
private theorem box27686_14_gram457_run32_eq : (box27686_14_gram457_run0.bind (run row27686Orientation.signs 20 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a371537143717621)) = box27686_14_gram457_run32 := by decide +kernel

private theorem box27686_14_gram457_run : box27686_14_gram453_right.bind (run row27686Orientation.signs 52 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a3715371437176217321a94021309610321063b843a76475b3756375617575a371a390a3b7832173a07391436072b7627632643287a18671a4715471a37163715371437170317621) = box27686_14_gram457_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a3715371437176217321a94021309610321063b843a76475b3756375617575a371a390a3b7832173a07391436072b7627632643287a18671a4715471a37163715371437170317621 box27686_14_gram457_run0_eq (box27686_14_gram457_run32_eq)

def box27686_14_gram457 : Tree 12 := .close 52 0x719661a5967491746174976497a36493a673a173a963a6537653964371326471a3715371437176217321a94021309610321063b843a76475b3756375617575a371a390a3b7832173a07391436072b7627632643287a18671a4715471a37163715371437170317621
private theorem box27686_14_gram457_checked : box27686_14_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram453_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram457_run (by decide +kernel)

def box27686_14_gram453 : Tree 12 := .split 46 0x61a5a6212130321061a5a2732173a6212130321061a5a27321732130321021734231a0314031a9402130321043a787a375a371a3a1732173a073a471a37153714371a031703140312130321043a775a371a3a17321737653a3712130 1 7 (-52051144306950) box27686_14_gram454 box27686_14_gram457
private theorem box27686_14_gram453_checked : box27686_14_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram453_run box27686_14_gram453_left_eq box27686_14_gram453_right_eq box27686_14_gram454_checked box27686_14_gram457_checked

def box27686_14_gram451 : Tree 12 := .split 48 0xa65363523210a2735273217321306320321075a32173a953605273a15371503195402130321075a352a350a3a2735273a1732173a073507354a173a15471a37153719541a0312130321075a371a3a173217354a173a1a4715471a37121303210 3 7 (-5424953172723) box27686_14_gram452 box27686_14_gram453
theorem box27686_14_gram451_checked : box27686_14_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram435_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram451_run box27686_14_gram451_left_eq box27686_14_gram451_right_eq box27686_14_gram452_checked box27686_14_gram453_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
