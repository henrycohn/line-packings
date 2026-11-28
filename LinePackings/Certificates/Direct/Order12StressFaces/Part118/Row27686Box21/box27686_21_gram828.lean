module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram814_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173))).map Grid.toRows)
private def box27686_21_gram828_run0 : Option (Grid 12) := box27686_21_gram828_run0Rows.map Grid.ofRows
private theorem box27686_21_gram828_run0_eq : (box27686_21_gram814_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173)) = box27686_21_gram828_run0 := by decide +kernel

private theorem box27686_21_gram828_run : box27686_21_gram814_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173) = box27686_21_gram828_run0 :=
  box27686_21_gram828_run0_eq

private def box27686_21_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram828_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram828_left : Option (Grid 12) := box27686_21_gram828_leftRows.map Grid.ofRows
private theorem box27686_21_gram828_left_eq : splitChild? row27686Orientation.signs box27686_21_gram828_run0 0 0 1 10 (93538505663265) false = box27686_21_gram828_left := by decide +kernel

private def box27686_21_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram828_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram828_right : Option (Grid 12) := box27686_21_gram828_rightRows.map Grid.ofRows
private theorem box27686_21_gram828_right_eq : splitChild? row27686Orientation.signs box27686_21_gram828_run0 0 0 1 10 (93538505663265) true = box27686_21_gram828_right := by decide +kernel

private def box27686_21_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram828_left.bind (run row27686Orientation.signs 8 0x537132108173637287a175a121303210))).map Grid.toRows)
private def box27686_21_gram829_run0 : Option (Grid 12) := box27686_21_gram829_run0Rows.map Grid.ofRows
private theorem box27686_21_gram829_run0_eq : (box27686_21_gram828_left.bind (run row27686Orientation.signs 8 0x537132108173637287a175a121303210)) = box27686_21_gram829_run0 := by decide +kernel

private theorem box27686_21_gram829_run : box27686_21_gram828_left.bind (run row27686Orientation.signs 8 0x537132108173637287a175a121303210) = box27686_21_gram829_run0 :=
  box27686_21_gram829_run0_eq

private def box27686_21_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram829_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram829_left : Option (Grid 12) := box27686_21_gram829_leftRows.map Grid.ofRows
private theorem box27686_21_gram829_left_eq : splitChild? row27686Orientation.signs box27686_21_gram829_run0 0 0 3 7 (29869923550216) false = box27686_21_gram829_left := by decide +kernel

private def box27686_21_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram829_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram829_right : Option (Grid 12) := box27686_21_gram829_rightRows.map Grid.ofRows
private theorem box27686_21_gram829_right_eq : splitChild? row27686Orientation.signs box27686_21_gram829_run0 0 0 3 7 (29869923550216) true = box27686_21_gram829_right := by decide +kernel

private def box27686_21_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram829_left.bind (run row27686Orientation.signs 32 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1a371a62186212130321061a5a273827381732173713287a1a371a62121303210a2738173217376536152713287a121303210857352738173217387a1a3715371))).map Grid.toRows)
private def box27686_21_gram830_run0 : Option (Grid 12) := box27686_21_gram830_run0Rows.map Grid.ofRows
private theorem box27686_21_gram830_run0_eq : (box27686_21_gram829_left.bind (run row27686Orientation.signs 32 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1a371a62186212130321061a5a273827381732173713287a1a371a62121303210a2738173217376536152713287a121303210857352738173217387a1a3715371)) = box27686_21_gram830_run0 := by decide +kernel

private def box27686_21_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram830_run0.bind (run row27686Orientation.signs 32 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1))).map Grid.toRows)
private def box27686_21_gram830_run32 : Option (Grid 12) := box27686_21_gram830_run32Rows.map Grid.ofRows
private theorem box27686_21_gram830_run32_eq : (box27686_21_gram830_run0.bind (run row27686Orientation.signs 32 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1)) = box27686_21_gram830_run32 := by decide +kernel

private def box27686_21_gram830_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram830_run32.bind (run row27686Orientation.signs 17 0x10535362532150213210638752862186857661758673857382735273817361737563))).map Grid.toRows)
private def box27686_21_gram830_run64 : Option (Grid 12) := box27686_21_gram830_run64Rows.map Grid.ofRows
private theorem box27686_21_gram830_run64_eq : (box27686_21_gram830_run32.bind (run row27686Orientation.signs 17 0x10535362532150213210638752862186857661758673857382735273817361737563)) = box27686_21_gram830_run64 := by decide +kernel

private theorem box27686_21_gram830_run : box27686_21_gram829_left.bind (run row27686Orientation.signs 81 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1a371a62186212130321061a5a273827381732173713287a1a371a62121303210a2738173217376536152713287a121303210857352738173217387a1a3715371) = box27686_21_gram830_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1a371a62186212130321061a5a273827381732173713287a1a371a62121303210a2738173217376536152713287a121303210857352738173217387a1a3715371 box27686_21_gram830_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1 box27686_21_gram830_run32_eq (box27686_21_gram830_run64_eq))

def box27686_21_gram830 : Tree 12 := .close 81 0x105353625321502132106387528621868576617586738573827352738173617375637653763275a1537163213210638761757632713287a175a121303210638781732173713287a1862176212130321063a861a5a685857381732173713287a185a1a371a62186212130321061a5a273827381732173713287a1a371a62121303210a2738173217376536152713287a121303210857352738173217387a1a3715371
private theorem box27686_21_gram830_checked : box27686_21_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram830_run (by decide +kernel)

private def box27686_21_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram829_right.bind (run row27686Orientation.signs 12 0x2130321052738173217387a1213032108173217387a18471))).map Grid.toRows)
private def box27686_21_gram831_run0 : Option (Grid 12) := box27686_21_gram831_run0Rows.map Grid.ofRows
private theorem box27686_21_gram831_run0_eq : (box27686_21_gram829_right.bind (run row27686Orientation.signs 12 0x2130321052738173217387a1213032108173217387a18471)) = box27686_21_gram831_run0 := by decide +kernel

private theorem box27686_21_gram831_run : box27686_21_gram829_right.bind (run row27686Orientation.signs 12 0x2130321052738173217387a1213032108173217387a18471) = box27686_21_gram831_run0 :=
  box27686_21_gram831_run0_eq

private def box27686_21_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram831_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram831_left : Option (Grid 12) := box27686_21_gram831_leftRows.map Grid.ofRows
private theorem box27686_21_gram831_left_eq : splitChild? row27686Orientation.signs box27686_21_gram831_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram831_left := by decide +kernel

private def box27686_21_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram831_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram831_right : Option (Grid 12) := box27686_21_gram831_rightRows.map Grid.ofRows
private theorem box27686_21_gram831_right_eq : splitChild? row27686Orientation.signs box27686_21_gram831_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram831_right := by decide +kernel

private def box27686_21_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram831_left.bind (run row27686Orientation.signs 32 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a98397838273527381739753a65376539543635287a184a1547153714371954140318621984084a743a761a58273527381738073a653635287a175a1a4715471a3715371437140717031))).map Grid.toRows)
private def box27686_21_gram832_run0 : Option (Grid 12) := box27686_21_gram832_run0Rows.map Grid.ofRows
private theorem box27686_21_gram832_run0_eq : (box27686_21_gram831_left.bind (run row27686Orientation.signs 32 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a98397838273527381739753a65376539543635287a184a1547153714371954140318621984084a743a761a58273527381738073a653635287a175a1a4715471a3715371437140717031)) = box27686_21_gram832_run0 := by decide +kernel

private def box27686_21_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram832_run0.bind (run row27686Orientation.signs 25 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a9839783827352738173))).map Grid.toRows)
private def box27686_21_gram832_run32 : Option (Grid 12) := box27686_21_gram832_run32Rows.map Grid.ofRows
private theorem box27686_21_gram832_run32_eq : (box27686_21_gram832_run0.bind (run row27686Orientation.signs 25 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a9839783827352738173)) = box27686_21_gram832_run32 := by decide +kernel

private theorem box27686_21_gram832_run : box27686_21_gram831_left.bind (run row27686Orientation.signs 57 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a98397838273527381739753a65376539543635287a184a1547153714371954140318621984084a743a761a58273527381738073a653635287a175a1a4715471a3715371437140717031) = box27686_21_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a98397838273527381739753a65376539543635287a184a1547153714371954140318621984084a743a761a58273527381738073a653635287a175a1a4715471a3715371437140717031 box27686_21_gram832_run0_eq (box27686_21_gram832_run32_eq)

def box27686_21_gram832 : Tree 12 := .close 57 0x826186b961a996b898b6a6856152967185718541973186217621984096b861a5a974987491748493a98397838273527381739753a65376539543635287a184a1547153714371954140318621984084a743a761a58273527381738073a653635287a175a1a4715471a3715371437140717031
private theorem box27686_21_gram832_checked : box27686_21_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram832_run (by decide +kernel)

private def box27686_21_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram831_right.bind (run row27686Orientation.signs 27 0x2186617582736182763287a1867121303210638761758273817386217621615287a16321213032108273527381732173765387a175a1))).map Grid.toRows)
private def box27686_21_gram833_run0 : Option (Grid 12) := box27686_21_gram833_run0Rows.map Grid.ofRows
private theorem box27686_21_gram833_run0_eq : (box27686_21_gram831_right.bind (run row27686Orientation.signs 27 0x2186617582736182763287a1867121303210638761758273817386217621615287a16321213032108273527381732173765387a175a1)) = box27686_21_gram833_run0 := by decide +kernel

private theorem box27686_21_gram833_run : box27686_21_gram831_right.bind (run row27686Orientation.signs 27 0x2186617582736182763287a1867121303210638761758273817386217621615287a16321213032108273527381732173765387a175a1) = box27686_21_gram833_run0 :=
  box27686_21_gram833_run0_eq

def box27686_21_gram833 : Tree 12 := .close 27 0x2186617582736182763287a1867121303210638761758273817386217621615287a16321213032108273527381732173765387a175a1
private theorem box27686_21_gram833_checked : box27686_21_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram833_run (by decide +kernel)

def box27686_21_gram831 : Tree 12 := .split 12 0x2130321052738173217387a1213032108173217387a18471 1 7 (-36381919437511) box27686_21_gram832 box27686_21_gram833
private theorem box27686_21_gram831_checked : box27686_21_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram829_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram831_run box27686_21_gram831_left_eq box27686_21_gram831_right_eq box27686_21_gram832_checked box27686_21_gram833_checked

def box27686_21_gram829 : Tree 12 := .split 8 0x537132108173637287a175a121303210 3 7 (29869923550216) box27686_21_gram830 box27686_21_gram831
private theorem box27686_21_gram829_checked : box27686_21_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram829_run box27686_21_gram829_left_eq box27686_21_gram829_right_eq box27686_21_gram830_checked box27686_21_gram831_checked

private def box27686_21_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram828_right.bind (run row27686Orientation.signs 6 0x87a3637275a154a1a3713210))).map Grid.toRows)
private def box27686_21_gram834_run0 : Option (Grid 12) := box27686_21_gram834_run0Rows.map Grid.ofRows
private theorem box27686_21_gram834_run0_eq : (box27686_21_gram828_right.bind (run row27686Orientation.signs 6 0x87a3637275a154a1a3713210)) = box27686_21_gram834_run0 := by decide +kernel

private theorem box27686_21_gram834_run : box27686_21_gram828_right.bind (run row27686Orientation.signs 6 0x87a3637275a154a1a3713210) = box27686_21_gram834_run0 :=
  box27686_21_gram834_run0_eq

private def box27686_21_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram834_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram834_left : Option (Grid 12) := box27686_21_gram834_leftRows.map Grid.ofRows
private theorem box27686_21_gram834_left_eq : splitChild? row27686Orientation.signs box27686_21_gram834_run0 0 0 3 7 (29869923550216) false = box27686_21_gram834_left := by decide +kernel

private def box27686_21_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram834_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram834_right : Option (Grid 12) := box27686_21_gram834_rightRows.map Grid.ofRows
private theorem box27686_21_gram834_right_eq : splitChild? row27686Orientation.signs box27686_21_gram834_run0 0 0 3 7 (29869923550216) true = box27686_21_gram834_right := by decide +kernel

private def box27686_21_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram834_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a6218173713287a1213032108173217387a12130321081732173713287a121303210a2738173217387a1817387a18173713287a1a3712130321081732173615287a121303210527321735371))).map Grid.toRows)
private def box27686_21_gram835_run0 : Option (Grid 12) := box27686_21_gram835_run0Rows.map Grid.ofRows
private theorem box27686_21_gram835_run0_eq : (box27686_21_gram834_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a6218173713287a1213032108173217387a12130321081732173713287a121303210a2738173217387a1817387a18173713287a1a3712130321081732173615287a121303210527321735371)) = box27686_21_gram835_run0 := by decide +kernel

private def box27686_21_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram835_run0.bind (run row27686Orientation.signs 9 0x61a5817387a1a6218173713287a121303210))).map Grid.toRows)
private def box27686_21_gram835_run32 : Option (Grid 12) := box27686_21_gram835_run32Rows.map Grid.ofRows
private theorem box27686_21_gram835_run32_eq : (box27686_21_gram835_run0.bind (run row27686Orientation.signs 9 0x61a5817387a1a6218173713287a121303210)) = box27686_21_gram835_run32 := by decide +kernel

private theorem box27686_21_gram835_run : box27686_21_gram834_left.bind (run row27686Orientation.signs 41 0x61a5817387a1a6218173713287a1213032108173217387a12130321081732173713287a121303210a2738173217387a1817387a18173713287a1a3712130321081732173615287a121303210527321735371) = box27686_21_gram835_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5817387a1a6218173713287a1213032108173217387a12130321081732173713287a121303210a2738173217387a1817387a18173713287a1a3712130321081732173615287a121303210527321735371 box27686_21_gram835_run0_eq (box27686_21_gram835_run32_eq)

private def box27686_21_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram835_run32 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram835_left : Option (Grid 12) := box27686_21_gram835_leftRows.map Grid.ofRows
private theorem box27686_21_gram835_left_eq : splitChild? row27686Orientation.signs box27686_21_gram835_run32 0 0 1 10 (104969822908416) false = box27686_21_gram835_left := by decide +kernel

private def box27686_21_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram835_run32 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram835_right : Option (Grid 12) := box27686_21_gram835_rightRows.map Grid.ofRows
private theorem box27686_21_gram835_right_eq : splitChild? row27686Orientation.signs box27686_21_gram835_run32 0 0 1 10 (104969822908416) true = box27686_21_gram835_right := by decide +kernel

private def box27686_21_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram835_left.bind (run row27686Orientation.signs 24 0x7632763163b8b3a6ba8661a5a681a62186216321b3a8ba8661a58273817387a1a6818261862161a58273817387a1a621))).map Grid.toRows)
private def box27686_21_gram836_run0 : Option (Grid 12) := box27686_21_gram836_run0Rows.map Grid.ofRows
private theorem box27686_21_gram836_run0_eq : (box27686_21_gram835_left.bind (run row27686Orientation.signs 24 0x7632763163b8b3a6ba8661a5a681a62186216321b3a8ba8661a58273817387a1a6818261862161a58273817387a1a621)) = box27686_21_gram836_run0 := by decide +kernel

private theorem box27686_21_gram836_run : box27686_21_gram835_left.bind (run row27686Orientation.signs 24 0x7632763163b8b3a6ba8661a5a681a62186216321b3a8ba8661a58273817387a1a6818261862161a58273817387a1a621) = box27686_21_gram836_run0 :=
  box27686_21_gram836_run0_eq

def box27686_21_gram836 : Tree 12 := .close 24 0x7632763163b8b3a6ba8661a5a681a62186216321b3a8ba8661a58273817387a1a6818261862161a58273817387a1a621
private theorem box27686_21_gram836_checked : box27686_21_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram835_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram836_run (by decide +kernel)

private def box27686_21_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram835_right.bind (run row27686Orientation.signs 32 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b58661a5b375b7838273817387a185a1a68153718261a6218621b58661a585738273817387a185a1a681a621862161a58273817387a1a621a273817387a175a1a371))).map Grid.toRows)
private def box27686_21_gram837_run0 : Option (Grid 12) := box27686_21_gram837_run0Rows.map Grid.ofRows
private theorem box27686_21_gram837_run0_eq : (box27686_21_gram835_right.bind (run row27686Orientation.signs 32 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b58661a5b375b7838273817387a185a1a68153718261a6218621b58661a585738273817387a185a1a681a621862161a58273817387a1a621a273817387a175a1a371)) = box27686_21_gram837_run0 := by decide +kernel

private def box27686_21_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram837_run0.bind (run row27686Orientation.signs 12 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b586))).map Grid.toRows)
private def box27686_21_gram837_run32 : Option (Grid 12) := box27686_21_gram837_run32Rows.map Grid.ofRows
private theorem box27686_21_gram837_run32_eq : (box27686_21_gram837_run0.bind (run row27686Orientation.signs 12 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b586)) = box27686_21_gram837_run32 := by decide +kernel

private theorem box27686_21_gram837_run : box27686_21_gram835_right.bind (run row27686Orientation.signs 44 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b58661a5b375b7838273817387a185a1a68153718261a6218621b58661a585738273817387a185a1a681a621862161a58273817387a1a621a273817387a175a1a371) = box27686_21_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b58661a5b375b7838273817387a185a1a68153718261a6218621b58661a585738273817387a185a1a681a621862161a58273817387a1a621a273817387a175a1a371 box27686_21_gram837_run0_eq (box27686_21_gram837_run32_eq)

def box27686_21_gram837 : Tree 12 := .close 44 0x7632763163b8b3a6ba8661a5b375a6218621632163b8b58661a5b375b7838273817387a185a1a68153718261a6218621b58661a585738273817387a185a1a681a621862161a58273817387a1a621a273817387a175a1a371
private theorem box27686_21_gram837_checked : box27686_21_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram835_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram837_run (by decide +kernel)

def box27686_21_gram835 : Tree 12 := .split 41 0x61a5817387a1a6218173713287a1213032108173217387a12130321081732173713287a121303210a2738173217387a1817387a18173713287a1a3712130321081732173615287a121303210527321735371 1 10 (104969822908416) box27686_21_gram836 box27686_21_gram837
private theorem box27686_21_gram835_checked : box27686_21_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram834_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram835_run box27686_21_gram835_left_eq box27686_21_gram835_right_eq box27686_21_gram836_checked box27686_21_gram837_checked

private def box27686_21_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram834_right.bind (run row27686Orientation.signs 32 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a62161a5a273817387a1a621321061a58173217387a1a6212130321061a5817387a1a621a2738173217387a121303210615221303210527321737653a371))).map Grid.toRows)
private def box27686_21_gram838_run0 : Option (Grid 12) := box27686_21_gram838_run0Rows.map Grid.ofRows
private theorem box27686_21_gram838_run0_eq : (box27686_21_gram834_right.bind (run row27686Orientation.signs 32 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a62161a5a273817387a1a621321061a58173217387a1a6212130321061a5817387a1a621a2738173217387a121303210615221303210527321737653a371)) = box27686_21_gram838_run0 := by decide +kernel

private def box27686_21_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram838_run0.bind (run row27686Orientation.signs 23 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a581732173))).map Grid.toRows)
private def box27686_21_gram838_run32 : Option (Grid 12) := box27686_21_gram838_run32Rows.map Grid.ofRows
private theorem box27686_21_gram838_run32_eq : (box27686_21_gram838_run0.bind (run row27686Orientation.signs 23 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a581732173)) = box27686_21_gram838_run32 := by decide +kernel

private theorem box27686_21_gram838_run : box27686_21_gram834_right.bind (run row27686Orientation.signs 55 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a62161a5a273817387a1a621321061a58173217387a1a6212130321061a5817387a1a621a2738173217387a121303210615221303210527321737653a371) = box27686_21_gram838_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a62161a5a273817387a1a621321061a58173217387a1a6212130321061a5817387a1a621a2738173217387a121303210615221303210527321737653a371 box27686_21_gram838_run0_eq (box27686_21_gram838_run32_eq)

private def box27686_21_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram838_run32 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram838_left : Option (Grid 12) := box27686_21_gram838_leftRows.map Grid.ofRows
private theorem box27686_21_gram838_left_eq : splitChild? row27686Orientation.signs box27686_21_gram838_run32 0 0 1 7 (-36381919437511) false = box27686_21_gram838_left := by decide +kernel

private def box27686_21_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram838_run32 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram838_right : Option (Grid 12) := box27686_21_gram838_rightRows.map Grid.ofRows
private theorem box27686_21_gram838_right_eq : splitChild? row27686Orientation.signs box27686_21_gram838_run32 0 0 1 7 (-36381919437511) true = box27686_21_gram838_right := by decide +kernel

private def box27686_21_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram838_left.bind (run row27686Orientation.signs 32 0x718381738162873287a1826186b996b898b68273817387a19671973186219840914061a58473827381738073914387a1847143714031a62143a7a273817387a1a471a371437170317621))).map Grid.toRows)
private def box27686_21_gram839_run0 : Option (Grid 12) := box27686_21_gram839_run0Rows.map Grid.ofRows
private theorem box27686_21_gram839_run0_eq : (box27686_21_gram838_left.bind (run row27686Orientation.signs 32 0x718381738162873287a1826186b996b898b68273817387a19671973186219840914061a58473827381738073914387a1847143714031a62143a7a273817387a1a471a371437170317621)) = box27686_21_gram839_run0 := by decide +kernel

private def box27686_21_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram839_run0.bind (run row27686Orientation.signs 5 0x718381738162873287a1))).map Grid.toRows)
private def box27686_21_gram839_run32 : Option (Grid 12) := box27686_21_gram839_run32Rows.map Grid.ofRows
private theorem box27686_21_gram839_run32_eq : (box27686_21_gram839_run0.bind (run row27686Orientation.signs 5 0x718381738162873287a1)) = box27686_21_gram839_run32 := by decide +kernel

private theorem box27686_21_gram839_run : box27686_21_gram838_left.bind (run row27686Orientation.signs 37 0x718381738162873287a1826186b996b898b68273817387a19671973186219840914061a58473827381738073914387a1847143714031a62143a7a273817387a1a471a371437170317621) = box27686_21_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x718381738162873287a1826186b996b898b68273817387a19671973186219840914061a58473827381738073914387a1847143714031a62143a7a273817387a1a471a371437170317621 box27686_21_gram839_run0_eq (box27686_21_gram839_run32_eq)

def box27686_21_gram839 : Tree 12 := .close 37 0x718381738162873287a1826186b996b898b68273817387a19671973186219840914061a58473827381738073914387a1847143714031a62143a7a273817387a1a471a371437170317621
private theorem box27686_21_gram839_checked : box27686_21_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram838_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram839_run (by decide +kernel)

private def box27686_21_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram838_right.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a26072703287a1647182614231a621862176216021213032106175a27382738173217387a184715371403176212130321043a78173217387a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_21_gram840_run0 : Option (Grid 12) := box27686_21_gram840_run0Rows.map Grid.ofRows
private theorem box27686_21_gram840_run0_eq : (box27686_21_gram838_right.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a26072703287a1647182614231a621862176216021213032106175a27382738173217387a184715371403176212130321043a78173217387a175a1a4715471a37143717031)) = box27686_21_gram840_run0 := by decide +kernel

private def box27686_21_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram840_run0.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a260727032))).map Grid.toRows)
private def box27686_21_gram840_run32 : Option (Grid 12) := box27686_21_gram840_run32Rows.map Grid.ofRows
private theorem box27686_21_gram840_run32_eq : (box27686_21_gram840_run0.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a260727032)) = box27686_21_gram840_run32 := by decide +kernel

private def box27686_21_gram840_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram840_run32.bind (run row27686Orientation.signs 21 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b6))).map Grid.toRows)
private def box27686_21_gram840_run64 : Option (Grid 12) := box27686_21_gram840_run64Rows.map Grid.ofRows
private theorem box27686_21_gram840_run64_eq : (box27686_21_gram840_run32.bind (run row27686Orientation.signs 21 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b6)) = box27686_21_gram840_run64 := by decide +kernel

private theorem box27686_21_gram840_run : box27686_21_gram838_right.bind (run row27686Orientation.signs 85 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a26072703287a1647182614231a621862176216021213032106175a27382738173217387a184715371403176212130321043a78173217387a175a1a4715471a37143717031) = box27686_21_gram840_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a26072703287a1647182614231a621862176216021213032106175a27382738173217387a184715371403176212130321043a78173217387a175a1a4715471a37143717031 box27686_21_gram840_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a260727032 box27686_21_gram840_run32_eq (box27686_21_gram840_run64_eq))

def box27686_21_gram840 : Tree 12 := .close 85 0x5362321063b996b8b39898b65273867176219840964096b898b684a26021984096402130321096b898b664a561a5a273827381732173807384a2607287a1a6818671647182614231a62176216021984096402130321064a561a5a273827381732173807384a26072703287a1647182614231a621862176216021213032106175a27382738173217387a184715371403176212130321043a78173217387a175a1a4715471a37143717031
private theorem box27686_21_gram840_checked : box27686_21_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram838_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram840_run (by decide +kernel)

def box27686_21_gram838 : Tree 12 := .split 55 0x817387a161a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a62161a5a273817387a1a621321061a58173217387a1a6212130321061a5817387a1a621a2738173217387a121303210615221303210527321737653a371 1 7 (-36381919437511) box27686_21_gram839 box27686_21_gram840
private theorem box27686_21_gram838_checked : box27686_21_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram834_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram838_run box27686_21_gram838_left_eq box27686_21_gram838_right_eq box27686_21_gram839_checked box27686_21_gram840_checked

def box27686_21_gram834 : Tree 12 := .split 6 0x87a3637275a154a1a3713210 3 7 (29869923550216) box27686_21_gram835 box27686_21_gram838
private theorem box27686_21_gram834_checked : box27686_21_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram828_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram834_run box27686_21_gram834_left_eq box27686_21_gram834_right_eq box27686_21_gram835_checked box27686_21_gram838_checked

def box27686_21_gram828 : Tree 12 := .split 7 0x2173213032102173213032102173 1 10 (93538505663265) box27686_21_gram829 box27686_21_gram834
theorem box27686_21_gram828_checked : box27686_21_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram828_run box27686_21_gram828_left_eq box27686_21_gram828_right_eq box27686_21_gram829_checked box27686_21_gram834_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
