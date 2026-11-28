module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram705_right.bind (run row27686Orientation.signs 3 0x217332102173))).map Grid.toRows)
private def box27686_17_gram721_run0 : Option (Grid 12) := box27686_17_gram721_run0Rows.map Grid.ofRows
private theorem box27686_17_gram721_run0_eq : (box27686_17_gram705_right.bind (run row27686Orientation.signs 3 0x217332102173)) = box27686_17_gram721_run0 := by decide +kernel

private theorem box27686_17_gram721_run : box27686_17_gram705_right.bind (run row27686Orientation.signs 3 0x217332102173) = box27686_17_gram721_run0 :=
  box27686_17_gram721_run0_eq

private def box27686_17_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram721_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram721_left : Option (Grid 12) := box27686_17_gram721_leftRows.map Grid.ofRows
private theorem box27686_17_gram721_left_eq : splitChild? row27686Orientation.signs box27686_17_gram721_run0 0 0 1 10 (91901038730146) false = box27686_17_gram721_left := by decide +kernel

private def box27686_17_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram721_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram721_right : Option (Grid 12) := box27686_17_gram721_rightRows.map Grid.ofRows
private theorem box27686_17_gram721_right_eq : splitChild? row27686Orientation.signs box27686_17_gram721_run0 0 0 1 10 (91901038730146) true = box27686_17_gram721_right := by decide +kernel

private def box27686_17_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram721_left.bind (run row27686Orientation.signs 9 0x84713210217321303210217375a121303210))).map Grid.toRows)
private def box27686_17_gram722_run0 : Option (Grid 12) := box27686_17_gram722_run0Rows.map Grid.ofRows
private theorem box27686_17_gram722_run0_eq : (box27686_17_gram721_left.bind (run row27686Orientation.signs 9 0x84713210217321303210217375a121303210)) = box27686_17_gram722_run0 := by decide +kernel

private theorem box27686_17_gram722_run : box27686_17_gram721_left.bind (run row27686Orientation.signs 9 0x84713210217321303210217375a121303210) = box27686_17_gram722_run0 :=
  box27686_17_gram722_run0_eq

private def box27686_17_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram722_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram722_left : Option (Grid 12) := box27686_17_gram722_leftRows.map Grid.ofRows
private theorem box27686_17_gram722_left_eq : splitChild? row27686Orientation.signs box27686_17_gram722_run0 0 0 3 7 (52111280490072) false = box27686_17_gram722_left := by decide +kernel

private def box27686_17_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram722_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram722_right : Option (Grid 12) := box27686_17_gram722_rightRows.map Grid.ofRows
private theorem box27686_17_gram722_right_eq : splitChild? row27686Orientation.signs box27686_17_gram722_run0 0 0 3 7 (52111280490072) true = box27686_17_gram722_right := by decide +kernel

private def box27686_17_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram722_left.bind (run row27686Orientation.signs 26 0x2130321052738173217387a1849098302130321081732173807387a1213032108173703287a12130632032102173607253717031))).map Grid.toRows)
private def box27686_17_gram723_run0 : Option (Grid 12) := box27686_17_gram723_run0Rows.map Grid.ofRows
private theorem box27686_17_gram723_run0_eq : (box27686_17_gram722_left.bind (run row27686Orientation.signs 26 0x2130321052738173217387a1849098302130321081732173807387a1213032108173703287a12130632032102173607253717031)) = box27686_17_gram723_run0 := by decide +kernel

private theorem box27686_17_gram723_run : box27686_17_gram722_left.bind (run row27686Orientation.signs 26 0x2130321052738173217387a1849098302130321081732173807387a1213032108173703287a12130632032102173607253717031) = box27686_17_gram723_run0 :=
  box27686_17_gram723_run0_eq

private def box27686_17_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram723_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram723_left : Option (Grid 12) := box27686_17_gram723_leftRows.map Grid.ofRows
private theorem box27686_17_gram723_left_eq : splitChild? row27686Orientation.signs box27686_17_gram723_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram723_left := by decide +kernel

private def box27686_17_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram723_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram723_right : Option (Grid 12) := box27686_17_gram723_rightRows.map Grid.ofRows
private theorem box27686_17_gram723_right_eq : splitChild? row27686Orientation.signs box27686_17_gram723_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram723_right := by decide +kernel

private def box27686_17_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram723_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a6859174978385735273a65376539843635287a184a1857153714371862184909180984084a743a761a58273527381738073a653635287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_17_gram724_run0 : Option (Grid 12) := box27686_17_gram724_run0Rows.map Grid.ofRows
private theorem box27686_17_gram724_run0_eq : (box27686_17_gram723_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a6859174978385735273a65376539843635287a184a1857153714371862184909180984084a743a761a58273527381738073a653635287a175a1a471a37153717031)) = box27686_17_gram724_run0 := by decide +kernel

private def box27686_17_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram724_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a685))).map Grid.toRows)
private def box27686_17_gram724_run32 : Option (Grid 12) := box27686_17_gram724_run32Rows.map Grid.ofRows
private theorem box27686_17_gram724_run32_eq : (box27686_17_gram724_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a685)) = box27686_17_gram724_run32 := by decide +kernel

private theorem box27686_17_gram724_run : box27686_17_gram723_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a6859174978385735273a65376539843635287a184a1857153714371862184909180984084a743a761a58273527381738073a653635287a175a1a471a37153717031) = box27686_17_gram724_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a6859174978385735273a65376539843635287a184a1857153714371862184909180984084a743a761a58273527381738073a653635287a175a1a471a37153717031 box27686_17_gram724_run0_eq (box27686_17_gram724_run32_eq)

def box27686_17_gram724 : Tree 12 := .close 47 0x63b996b8b39898b6867363527632987196719731762196b863a861a5a6859174978385735273a65376539843635287a184a1857153714371862184909180984084a743a761a58273527381738073a653635287a175a1a471a37153717031
private theorem box27686_17_gram724_checked : box27686_17_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram723_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram724_run (by decide +kernel)

private def box27686_17_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram723_right.bind (run row27686Orientation.signs 24 0x2186617582736182862176212130321061876175827387a176212130321061a581732173a6537653635287a175a1a371))).map Grid.toRows)
private def box27686_17_gram725_run0 : Option (Grid 12) := box27686_17_gram725_run0Rows.map Grid.ofRows
private theorem box27686_17_gram725_run0_eq : (box27686_17_gram723_right.bind (run row27686Orientation.signs 24 0x2186617582736182862176212130321061876175827387a176212130321061a581732173a6537653635287a175a1a371)) = box27686_17_gram725_run0 := by decide +kernel

private theorem box27686_17_gram725_run : box27686_17_gram723_right.bind (run row27686Orientation.signs 24 0x2186617582736182862176212130321061876175827387a176212130321061a581732173a6537653635287a175a1a371) = box27686_17_gram725_run0 :=
  box27686_17_gram725_run0_eq

def box27686_17_gram725 : Tree 12 := .close 24 0x2186617582736182862176212130321061876175827387a176212130321061a581732173a6537653635287a175a1a371
private theorem box27686_17_gram725_checked : box27686_17_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram725_run (by decide +kernel)

def box27686_17_gram723 : Tree 12 := .split 26 0x2130321052738173217387a1849098302130321081732173807387a1213032108173703287a12130632032102173607253717031 1 7 (-34295154944767) box27686_17_gram724 box27686_17_gram725
private theorem box27686_17_gram723_checked : box27686_17_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram722_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram723_run box27686_17_gram723_left_eq box27686_17_gram723_right_eq box27686_17_gram724_checked box27686_17_gram725_checked

private def box27686_17_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram722_right.bind (run row27686Orientation.signs 18 0x8490983021303210817380736372703287a12130321081737653637287a1213032102173))).map Grid.toRows)
private def box27686_17_gram726_run0 : Option (Grid 12) := box27686_17_gram726_run0Rows.map Grid.ofRows
private theorem box27686_17_gram726_run0_eq : (box27686_17_gram722_right.bind (run row27686Orientation.signs 18 0x8490983021303210817380736372703287a12130321081737653637287a1213032102173)) = box27686_17_gram726_run0 := by decide +kernel

private theorem box27686_17_gram726_run : box27686_17_gram722_right.bind (run row27686Orientation.signs 18 0x8490983021303210817380736372703287a12130321081737653637287a1213032102173) = box27686_17_gram726_run0 :=
  box27686_17_gram726_run0_eq

private def box27686_17_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram726_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram726_left : Option (Grid 12) := box27686_17_gram726_leftRows.map Grid.ofRows
private theorem box27686_17_gram726_left_eq : splitChild? row27686Orientation.signs box27686_17_gram726_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram726_left := by decide +kernel

private def box27686_17_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram726_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram726_right : Option (Grid 12) := box27686_17_gram726_rightRows.map Grid.ofRows
private theorem box27686_17_gram726_right_eq : splitChild? row27686Orientation.signs box27686_17_gram726_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram726_right := by decide +kernel

private def box27686_17_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram726_left.bind (run row27686Orientation.signs 32 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840321086a591748493a983978385738273527381732173a653635287a184a15471537143719840321084a743a7527381732173807387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_17_gram727_run0 : Option (Grid 12) := box27686_17_gram727_run0Rows.map Grid.ofRows
private theorem box27686_17_gram727_run0_eq : (box27686_17_gram726_left.bind (run row27686Orientation.signs 32 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840321086a591748493a983978385738273527381732173a653635287a184a15471537143719840321084a743a7527381732173807387a175a1a471a37153717031)) = box27686_17_gram727_run0 := by decide +kernel

private def box27686_17_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram727_run0.bind (run row27686Orientation.signs 32 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840))).map Grid.toRows)
private def box27686_17_gram727_run32 : Option (Grid 12) := box27686_17_gram727_run32Rows.map Grid.ofRows
private theorem box27686_17_gram727_run32_eq : (box27686_17_gram727_run0.bind (run row27686Orientation.signs 32 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840)) = box27686_17_gram727_run32 := by decide +kernel

private def box27686_17_gram727_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram727_run32.bind (run row27686Orientation.signs 6 0x98b696a58675a974a6739573))).map Grid.toRows)
private def box27686_17_gram727_run64 : Option (Grid 12) := box27686_17_gram727_run64Rows.map Grid.ofRows
private theorem box27686_17_gram727_run64_eq : (box27686_17_gram727_run32.bind (run row27686Orientation.signs 6 0x98b696a58675a974a6739573)) = box27686_17_gram727_run64 := by decide +kernel

private theorem box27686_17_gram727_run : box27686_17_gram726_left.bind (run row27686Orientation.signs 70 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840321086a591748493a983978385738273527381732173a653635287a184a15471537143719840321084a743a7527381732173807387a175a1a471a37153717031) = box27686_17_gram727_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840321086a591748493a983978385738273527381732173a653635287a184a15471537143719840321084a743a7527381732173807387a175a1a471a37153717031 box27686_17_gram727_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840 box27686_17_gram727_run32_eq (box27686_17_gram727_run64_eq))

def box27686_17_gram727 : Tree 12 := .close 70 0x98b696a58675a974a673957363527632857195419840321063b996b8b39891748193978387a1973190318621984061a58193917321738073a6539843635287a1847185419031403191809840321086a591748493a983978385738273527381732173a653635287a184a15471537143719840321084a743a7527381732173807387a175a1a471a37153717031
private theorem box27686_17_gram727_checked : box27686_17_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram727_run (by decide +kernel)

private def box27686_17_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram726_right.bind (run row27686Orientation.signs 32 0x3120218681766175826585738273817352637632867176213210638761876175763287a1867185712130321063a8a685617585738173635287a18571a621862176212130321061a5a273827352738173a6537653635287a153712130321052738173217387a175a1a3715371))).map Grid.toRows)
private def box27686_17_gram728_run0 : Option (Grid 12) := box27686_17_gram728_run0Rows.map Grid.ofRows
private theorem box27686_17_gram728_run0_eq : (box27686_17_gram726_right.bind (run row27686Orientation.signs 32 0x3120218681766175826585738273817352637632867176213210638761876175763287a1867185712130321063a8a685617585738173635287a18571a621862176212130321061a5a273827352738173a6537653635287a153712130321052738173217387a175a1a3715371)) = box27686_17_gram728_run0 := by decide +kernel

private def box27686_17_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram728_run0.bind (run row27686Orientation.signs 22 0x3120218681766175826585738273817352637632867176213210638761876175763287a18671857121303210))).map Grid.toRows)
private def box27686_17_gram728_run32 : Option (Grid 12) := box27686_17_gram728_run32Rows.map Grid.ofRows
private theorem box27686_17_gram728_run32_eq : (box27686_17_gram728_run0.bind (run row27686Orientation.signs 22 0x3120218681766175826585738273817352637632867176213210638761876175763287a18671857121303210)) = box27686_17_gram728_run32 := by decide +kernel

private theorem box27686_17_gram728_run : box27686_17_gram726_right.bind (run row27686Orientation.signs 54 0x3120218681766175826585738273817352637632867176213210638761876175763287a1867185712130321063a8a685617585738173635287a18571a621862176212130321061a5a273827352738173a6537653635287a153712130321052738173217387a175a1a3715371) = box27686_17_gram728_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x3120218681766175826585738273817352637632867176213210638761876175763287a1867185712130321063a8a685617585738173635287a18571a621862176212130321061a5a273827352738173a6537653635287a153712130321052738173217387a175a1a3715371 box27686_17_gram728_run0_eq (box27686_17_gram728_run32_eq)

def box27686_17_gram728 : Tree 12 := .close 54 0x3120218681766175826585738273817352637632867176213210638761876175763287a1867185712130321063a8a685617585738173635287a18571a621862176212130321061a5a273827352738173a6537653635287a153712130321052738173217387a175a1a3715371
private theorem box27686_17_gram728_checked : box27686_17_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram728_run (by decide +kernel)

def box27686_17_gram726 : Tree 12 := .split 18 0x8490983021303210817380736372703287a12130321081737653637287a1213032102173 1 7 (-34295154944767) box27686_17_gram727 box27686_17_gram728
private theorem box27686_17_gram726_checked : box27686_17_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram722_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram726_run box27686_17_gram726_left_eq box27686_17_gram726_right_eq box27686_17_gram727_checked box27686_17_gram728_checked

def box27686_17_gram722 : Tree 12 := .split 9 0x84713210217321303210217375a121303210 3 7 (52111280490072) box27686_17_gram723 box27686_17_gram726
private theorem box27686_17_gram722_checked : box27686_17_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram721_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram722_run box27686_17_gram722_left_eq box27686_17_gram722_right_eq box27686_17_gram723_checked box27686_17_gram726_checked

private def box27686_17_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram721_right.bind (run row27686Orientation.signs 11 0x2130321021732130321087a3217375a1a37121303210))).map Grid.toRows)
private def box27686_17_gram729_run0 : Option (Grid 12) := box27686_17_gram729_run0Rows.map Grid.ofRows
private theorem box27686_17_gram729_run0_eq : (box27686_17_gram721_right.bind (run row27686Orientation.signs 11 0x2130321021732130321087a3217375a1a37121303210)) = box27686_17_gram729_run0 := by decide +kernel

private theorem box27686_17_gram729_run : box27686_17_gram721_right.bind (run row27686Orientation.signs 11 0x2130321021732130321087a3217375a1a37121303210) = box27686_17_gram729_run0 :=
  box27686_17_gram729_run0_eq

private def box27686_17_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram729_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram729_left : Option (Grid 12) := box27686_17_gram729_leftRows.map Grid.ofRows
private theorem box27686_17_gram729_left_eq : splitChild? row27686Orientation.signs box27686_17_gram729_run0 0 0 3 7 (52111280490072) false = box27686_17_gram729_left := by decide +kernel

private def box27686_17_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram729_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram729_right : Option (Grid 12) := box27686_17_gram729_rightRows.map Grid.ofRows
private theorem box27686_17_gram729_right_eq : splitChild? row27686Orientation.signs box27686_17_gram729_run0 0 0 3 7 (52111280490072) true = box27686_17_gram729_right := by decide +kernel

private def box27686_17_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram729_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a621321061a5817387a1a62161a58173217387a1a6212130321061a5a6212130321061a5a27381732173213032102173a6537653635287a1213063203210527321736072a37153717031))).map Grid.toRows)
private def box27686_17_gram730_run0 : Option (Grid 12) := box27686_17_gram730_run0Rows.map Grid.ofRows
private theorem box27686_17_gram730_run0_eq : (box27686_17_gram729_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a621321061a5817387a1a62161a58173217387a1a6212130321061a5a6212130321061a5a27381732173213032102173a6537653635287a1213063203210527321736072a37153717031)) = box27686_17_gram730_run0 := by decide +kernel

private def box27686_17_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram730_run0.bind (run row27686Orientation.signs 8 0x61a5817387a1a621321061a5817387a1))).map Grid.toRows)
private def box27686_17_gram730_run32 : Option (Grid 12) := box27686_17_gram730_run32Rows.map Grid.ofRows
private theorem box27686_17_gram730_run32_eq : (box27686_17_gram730_run0.bind (run row27686Orientation.signs 8 0x61a5817387a1a621321061a5817387a1)) = box27686_17_gram730_run32 := by decide +kernel

private theorem box27686_17_gram730_run : box27686_17_gram729_left.bind (run row27686Orientation.signs 40 0x61a5817387a1a621321061a5817387a1a62161a58173217387a1a6212130321061a5a6212130321061a5a27381732173213032102173a6537653635287a1213063203210527321736072a37153717031) = box27686_17_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5817387a1a621321061a5817387a1a62161a58173217387a1a6212130321061a5a6212130321061a5a27381732173213032102173a6537653635287a1213063203210527321736072a37153717031 box27686_17_gram730_run0_eq (box27686_17_gram730_run32_eq)

private def box27686_17_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram730_run32 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram730_left : Option (Grid 12) := box27686_17_gram730_leftRows.map Grid.ofRows
private theorem box27686_17_gram730_left_eq : splitChild? row27686Orientation.signs box27686_17_gram730_run32 0 0 1 7 (-34295154944767) false = box27686_17_gram730_left := by decide +kernel

private def box27686_17_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram730_run32 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram730_right : Option (Grid 12) := box27686_17_gram730_rightRows.map Grid.ofRows
private theorem box27686_17_gram730_right_eq : splitChild? row27686Orientation.signs box27686_17_gram730_run32 0 0 1 7 (-34295154944767) true = box27686_17_gram730_right := by decide +kernel

private def box27686_17_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram730_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186216321984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621))).map Grid.toRows)
private def box27686_17_gram731_run0 : Option (Grid 12) := box27686_17_gram731_run0Rows.map Grid.ofRows
private theorem box27686_17_gram731_run0_eq : (box27686_17_gram730_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186216321984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621)) = box27686_17_gram731_run0 := by decide +kernel

private def box27686_17_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram731_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69671973186216321))).map Grid.toRows)
private def box27686_17_gram731_run32 : Option (Grid 12) := box27686_17_gram731_run32Rows.map Grid.ofRows
private theorem box27686_17_gram731_run32_eq : (box27686_17_gram731_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69671973186216321)) = box27686_17_gram731_run32 := by decide +kernel

private theorem box27686_17_gram731_run : box27686_17_gram730_left.bind (run row27686Orientation.signs 40 0x63b996b8b39898b69671973186216321984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621) = box27686_17_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69671973186216321984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621 box27686_17_gram731_run0_eq (box27686_17_gram731_run32_eq)

def box27686_17_gram731 : Tree 12 := .close 40 0x63b996b8b39898b69671973186216321984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621
private theorem box27686_17_gram731_checked : box27686_17_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram730_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram731_run (by decide +kernel)

private def box27686_17_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram730_right.bind (run row27686Orientation.signs 32 0x76326371763163b8b3a6ba86b375b783a3828732a68186718261a621762163212130321063a8b5866175a2738273817387a1a671867185715371a62176212130321061758173217387a175a1a3717621))).map Grid.toRows)
private def box27686_17_gram732_run0 : Option (Grid 12) := box27686_17_gram732_run0Rows.map Grid.ofRows
private theorem box27686_17_gram732_run0_eq : (box27686_17_gram730_right.bind (run row27686Orientation.signs 32 0x76326371763163b8b3a6ba86b375b783a3828732a68186718261a621762163212130321063a8b5866175a2738273817387a1a671867185715371a62176212130321061758173217387a175a1a3717621)) = box27686_17_gram732_run0 := by decide +kernel

private def box27686_17_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram732_run0.bind (run row27686Orientation.signs 8 0x76326371763163b8b3a6ba86b375b783))).map Grid.toRows)
private def box27686_17_gram732_run32 : Option (Grid 12) := box27686_17_gram732_run32Rows.map Grid.ofRows
private theorem box27686_17_gram732_run32_eq : (box27686_17_gram732_run0.bind (run row27686Orientation.signs 8 0x76326371763163b8b3a6ba86b375b783)) = box27686_17_gram732_run32 := by decide +kernel

private theorem box27686_17_gram732_run : box27686_17_gram730_right.bind (run row27686Orientation.signs 40 0x76326371763163b8b3a6ba86b375b783a3828732a68186718261a621762163212130321063a8b5866175a2738273817387a1a671867185715371a62176212130321061758173217387a175a1a3717621) = box27686_17_gram732_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x76326371763163b8b3a6ba86b375b783a3828732a68186718261a621762163212130321063a8b5866175a2738273817387a1a671867185715371a62176212130321061758173217387a175a1a3717621 box27686_17_gram732_run0_eq (box27686_17_gram732_run32_eq)

def box27686_17_gram732 : Tree 12 := .close 40 0x76326371763163b8b3a6ba86b375b783a3828732a68186718261a621762163212130321063a8b5866175a2738273817387a1a671867185715371a62176212130321061758173217387a175a1a3717621
private theorem box27686_17_gram732_checked : box27686_17_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram730_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram732_run (by decide +kernel)

def box27686_17_gram730 : Tree 12 := .split 40 0x61a5817387a1a621321061a5817387a1a62161a58173217387a1a6212130321061a5a6212130321061a5a27381732173213032102173a6537653635287a1213063203210527321736072a37153717031 1 7 (-34295154944767) box27686_17_gram731 box27686_17_gram732
private theorem box27686_17_gram730_checked : box27686_17_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram729_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram730_run box27686_17_gram730_left_eq box27686_17_gram730_right_eq box27686_17_gram731_checked box27686_17_gram732_checked

private def box27686_17_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram729_right.bind (run row27686Orientation.signs 3 0x637232102173))).map Grid.toRows)
private def box27686_17_gram733_run0 : Option (Grid 12) := box27686_17_gram733_run0Rows.map Grid.ofRows
private theorem box27686_17_gram733_run0_eq : (box27686_17_gram729_right.bind (run row27686Orientation.signs 3 0x637232102173)) = box27686_17_gram733_run0 := by decide +kernel

private theorem box27686_17_gram733_run : box27686_17_gram729_right.bind (run row27686Orientation.signs 3 0x637232102173) = box27686_17_gram733_run0 :=
  box27686_17_gram733_run0_eq

private def box27686_17_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram733_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram733_left : Option (Grid 12) := box27686_17_gram733_leftRows.map Grid.ofRows
private theorem box27686_17_gram733_left_eq : splitChild? row27686Orientation.signs box27686_17_gram733_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram733_left := by decide +kernel

private def box27686_17_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram733_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram733_right : Option (Grid 12) := box27686_17_gram733_rightRows.map Grid.ofRows
private theorem box27686_17_gram733_right_eq : splitChild? row27686Orientation.signs box27686_17_gram733_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram733_right := by decide +kernel

private def box27686_17_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram733_left.bind (run row27686Orientation.signs 32 0x61a5a27381732173a653635287a132108173217387a1321052738173217332108493217387a14031984032108493847381732173807387a15371437140319840321084a743a781732173807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_17_gram734_run0 : Option (Grid 12) := box27686_17_gram734_run0Rows.map Grid.ofRows
private theorem box27686_17_gram734_run0_eq : (box27686_17_gram733_left.bind (run row27686Orientation.signs 32 0x61a5a27381732173a653635287a132108173217387a1321052738173217332108493217387a14031984032108493847381732173807387a15371437140319840321084a743a781732173807387a175a1a471a37143717031)) = box27686_17_gram734_run0 := by decide +kernel

private def box27686_17_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram734_run0.bind (run row27686Orientation.signs 12 0x61a5a27381732173a653635287a132108173217387a13210))).map Grid.toRows)
private def box27686_17_gram734_run32 : Option (Grid 12) := box27686_17_gram734_run32Rows.map Grid.ofRows
private theorem box27686_17_gram734_run32_eq : (box27686_17_gram734_run0.bind (run row27686Orientation.signs 12 0x61a5a27381732173a653635287a132108173217387a13210)) = box27686_17_gram734_run32 := by decide +kernel

private theorem box27686_17_gram734_run : box27686_17_gram733_left.bind (run row27686Orientation.signs 44 0x61a5a27381732173a653635287a132108173217387a1321052738173217332108493217387a14031984032108493847381732173807387a15371437140319840321084a743a781732173807387a175a1a471a37143717031) = box27686_17_gram734_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a27381732173a653635287a132108173217387a1321052738173217332108493217387a14031984032108493847381732173807387a15371437140319840321084a743a781732173807387a175a1a471a37143717031 box27686_17_gram734_run0_eq (box27686_17_gram734_run32_eq)

private def box27686_17_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram734_run32 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram734_left : Option (Grid 12) := box27686_17_gram734_leftRows.map Grid.ofRows
private theorem box27686_17_gram734_left_eq : splitChild? row27686Orientation.signs box27686_17_gram734_run32 0 0 1 10 (103422215487222) false = box27686_17_gram734_left := by decide +kernel

private def box27686_17_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram734_run32 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram734_right : Option (Grid 12) := box27686_17_gram734_rightRows.map Grid.ofRows
private theorem box27686_17_gram734_right_eq : splitChild? row27686Orientation.signs box27686_17_gram734_run32 0 0 1 10 (103422215487222) true = box27686_17_gram734_right := by decide +kernel

private def box27686_17_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram734_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a5827352738173807387a175a184a1a471a371a6213210))).map Grid.toRows)
private def box27686_17_gram735_run0 : Option (Grid 12) := box27686_17_gram735_run0Rows.map Grid.ofRows
private theorem box27686_17_gram735_run0_eq : (box27686_17_gram734_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a5827352738173807387a175a184a1a471a371a6213210)) = box27686_17_gram735_run0 := by decide +kernel

private def box27686_17_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram735_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_17_gram735_run32 : Option (Grid 12) := box27686_17_gram735_run32Rows.map Grid.ofRows
private theorem box27686_17_gram735_run32_eq : (box27686_17_gram735_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_17_gram735_run32 := by decide +kernel

private theorem box27686_17_gram735_run : box27686_17_gram734_left.bind (run row27686Orientation.signs 33 0x98b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a5827352738173807387a175a184a1a471a371a6213210) = box27686_17_gram735_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a5827352738173807387a175a184a1a471a371a6213210 box27686_17_gram735_run0_eq (box27686_17_gram735_run32_eq)

def box27686_17_gram735 : Tree 12 := .close 33 0x98b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a5827352738173807387a175a184a1a471a371a6213210
private theorem box27686_17_gram735_checked : box27686_17_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram734_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram735_run (by decide +kernel)

private def box27686_17_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram734_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840914096b861a584939783827381738073975376539543914387a18471a6218621984061a595749783a273827381738073a65387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram736_run0 : Option (Grid 12) := box27686_17_gram736_run0Rows.map Grid.ofRows
private theorem box27686_17_gram736_run0_eq : (box27686_17_gram734_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840914096b861a584939783827381738073975376539543914387a18471a6218621984061a595749783a273827381738073a65387a175a184a154a1a471a371)) = box27686_17_gram736_run0 := by decide +kernel

private def box27686_17_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram736_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621))).map Grid.toRows)
private def box27686_17_gram736_run32 : Option (Grid 12) := box27686_17_gram736_run32Rows.map Grid.ofRows
private theorem box27686_17_gram736_run32_eq : (box27686_17_gram736_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621)) = box27686_17_gram736_run32 := by decide +kernel

private theorem box27686_17_gram736_run : box27686_17_gram734_right.bind (run row27686Orientation.signs 38 0x86b996b898b69671862176219840914096b861a584939783827381738073975376539543914387a18471a6218621984061a595749783a273827381738073a65387a175a184a154a1a471a371) = box27686_17_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69671862176219840914096b861a584939783827381738073975376539543914387a18471a6218621984061a595749783a273827381738073a65387a175a184a154a1a471a371 box27686_17_gram736_run0_eq (box27686_17_gram736_run32_eq)

def box27686_17_gram736 : Tree 12 := .close 38 0x86b996b898b69671862176219840914096b861a584939783827381738073975376539543914387a18471a6218621984061a595749783a273827381738073a65387a175a184a154a1a471a371
private theorem box27686_17_gram736_checked : box27686_17_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram734_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram736_run (by decide +kernel)

def box27686_17_gram734 : Tree 12 := .split 44 0x61a5a27381732173a653635287a132108173217387a1321052738173217332108493217387a14031984032108493847381732173807387a15371437140319840321084a743a781732173807387a175a1a471a37143717031 1 10 (103422215487222) box27686_17_gram735 box27686_17_gram736
private theorem box27686_17_gram734_checked : box27686_17_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram734_run box27686_17_gram734_left_eq box27686_17_gram734_right_eq box27686_17_gram735_checked box27686_17_gram736_checked

private def box27686_17_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram733_right.bind (run row27686Orientation.signs 32 0x84a761758173807387a1817387a186217621213032106175817387a176212130321061a582738173a65376539143635287a153712130321052738173217387a175a1a4715371437140717031))).map Grid.toRows)
private def box27686_17_gram737_run0 : Option (Grid 12) := box27686_17_gram737_run0Rows.map Grid.ofRows
private theorem box27686_17_gram737_run0_eq : (box27686_17_gram733_right.bind (run row27686Orientation.signs 32 0x84a761758173807387a1817387a186217621213032106175817387a176212130321061a582738173a65376539143635287a153712130321052738173217387a175a1a4715371437140717031)) = box27686_17_gram737_run0 := by decide +kernel

private def box27686_17_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram737_run0.bind (run row27686Orientation.signs 6 0x84a761758173807387a18173))).map Grid.toRows)
private def box27686_17_gram737_run32 : Option (Grid 12) := box27686_17_gram737_run32Rows.map Grid.ofRows
private theorem box27686_17_gram737_run32_eq : (box27686_17_gram737_run0.bind (run row27686Orientation.signs 6 0x84a761758173807387a18173)) = box27686_17_gram737_run32 := by decide +kernel

private theorem box27686_17_gram737_run : box27686_17_gram733_right.bind (run row27686Orientation.signs 38 0x84a761758173807387a1817387a186217621213032106175817387a176212130321061a582738173a65376539143635287a153712130321052738173217387a175a1a4715371437140717031) = box27686_17_gram737_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x84a761758173807387a1817387a186217621213032106175817387a176212130321061a582738173a65376539143635287a153712130321052738173217387a175a1a4715371437140717031 box27686_17_gram737_run0_eq (box27686_17_gram737_run32_eq)

private def box27686_17_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram737_run32 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram737_left : Option (Grid 12) := box27686_17_gram737_leftRows.map Grid.ofRows
private theorem box27686_17_gram737_left_eq : splitChild? row27686Orientation.signs box27686_17_gram737_run32 0 0 1 10 (103422215487222) false = box27686_17_gram737_left := by decide +kernel

private def box27686_17_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram737_run32 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram737_right : Option (Grid 12) := box27686_17_gram737_rightRows.map Grid.ofRows
private theorem box27686_17_gram737_right_eq : splitChild? row27686Orientation.signs box27686_17_gram737_run32 0 0 1 10 (103422215487222) true = box27686_17_gram737_right := by decide +kernel

private def box27686_17_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram737_left.bind (run row27686Orientation.signs 16 0x81626152826121303210528621866175857382735273817387a175a186718261))).map Grid.toRows)
private def box27686_17_gram738_run0 : Option (Grid 12) := box27686_17_gram738_run0Rows.map Grid.ofRows
private theorem box27686_17_gram738_run0_eq : (box27686_17_gram737_left.bind (run row27686Orientation.signs 16 0x81626152826121303210528621866175857382735273817387a175a186718261)) = box27686_17_gram738_run0 := by decide +kernel

private theorem box27686_17_gram738_run : box27686_17_gram737_left.bind (run row27686Orientation.signs 16 0x81626152826121303210528621866175857382735273817387a175a186718261) = box27686_17_gram738_run0 :=
  box27686_17_gram738_run0_eq

def box27686_17_gram738 : Tree 12 := .close 16 0x81626152826121303210528621866175857382735273817387a175a186718261
private theorem box27686_17_gram738_checked : box27686_17_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram737_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram738_run (by decide +kernel)

private def box27686_17_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram737_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a97496749783a9639753a382763287a164a1a681867164716371537182619541a940984096b863a8a68561758573a2738173a073807387a175a184a154a1a6718671a471a3719840))).map Grid.toRows)
private def box27686_17_gram739_run0 : Option (Grid 12) := box27686_17_gram739_run0Rows.map Grid.ofRows
private theorem box27686_17_gram739_run0_eq : (box27686_17_gram737_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a97496749783a9639753a382763287a164a1a681867164716371537182619541a940984096b863a8a68561758573a2738173a073807387a175a184a154a1a6718671a471a3719840)) = box27686_17_gram739_run0 := by decide +kernel

private def box27686_17_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram739_run0.bind (run row27686Orientation.signs 7 0x63a996b898b6a97496749783a963))).map Grid.toRows)
private def box27686_17_gram739_run32 : Option (Grid 12) := box27686_17_gram739_run32Rows.map Grid.ofRows
private theorem box27686_17_gram739_run32_eq : (box27686_17_gram739_run0.bind (run row27686Orientation.signs 7 0x63a996b898b6a97496749783a963)) = box27686_17_gram739_run32 := by decide +kernel

private theorem box27686_17_gram739_run : box27686_17_gram737_right.bind (run row27686Orientation.signs 39 0x63a996b898b6a97496749783a9639753a382763287a164a1a681867164716371537182619541a940984096b863a8a68561758573a2738173a073807387a175a184a154a1a6718671a471a3719840) = box27686_17_gram739_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63a996b898b6a97496749783a9639753a382763287a164a1a681867164716371537182619541a940984096b863a8a68561758573a2738173a073807387a175a184a154a1a6718671a471a3719840 box27686_17_gram739_run0_eq (box27686_17_gram739_run32_eq)

def box27686_17_gram739 : Tree 12 := .close 39 0x63a996b898b6a97496749783a9639753a382763287a164a1a681867164716371537182619541a940984096b863a8a68561758573a2738173a073807387a175a184a154a1a6718671a471a3719840
private theorem box27686_17_gram739_checked : box27686_17_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram737_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram739_run (by decide +kernel)

def box27686_17_gram737 : Tree 12 := .split 38 0x84a761758173807387a1817387a186217621213032106175817387a176212130321061a582738173a65376539143635287a153712130321052738173217387a175a1a4715371437140717031 1 10 (103422215487222) box27686_17_gram738 box27686_17_gram739
private theorem box27686_17_gram737_checked : box27686_17_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram737_run box27686_17_gram737_left_eq box27686_17_gram737_right_eq box27686_17_gram738_checked box27686_17_gram739_checked

def box27686_17_gram733 : Tree 12 := .split 3 0x637232102173 1 7 (-34295154944767) box27686_17_gram734 box27686_17_gram737
private theorem box27686_17_gram733_checked : box27686_17_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram729_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram733_run box27686_17_gram733_left_eq box27686_17_gram733_right_eq box27686_17_gram734_checked box27686_17_gram737_checked

def box27686_17_gram729 : Tree 12 := .split 11 0x2130321021732130321087a3217375a1a37121303210 3 7 (52111280490072) box27686_17_gram730 box27686_17_gram733
private theorem box27686_17_gram729_checked : box27686_17_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram721_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram729_run box27686_17_gram729_left_eq box27686_17_gram729_right_eq box27686_17_gram730_checked box27686_17_gram733_checked

def box27686_17_gram721 : Tree 12 := .split 3 0x217332102173 1 10 (91901038730146) box27686_17_gram722 box27686_17_gram729
theorem box27686_17_gram721_checked : box27686_17_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram705_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram721_run box27686_17_gram721_left_eq box27686_17_gram721_right_eq box27686_17_gram722_checked box27686_17_gram729_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
