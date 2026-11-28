module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram378_left.bind (run row27679Orientation.signs 3 0x819398439143))).map Grid.toRows)
private def box27679_15_gram379_run0 : Option (Grid 12) := box27679_15_gram379_run0Rows.map Grid.ofRows
private theorem box27679_15_gram379_run0_eq : (box27679_15_gram378_left.bind (run row27679Orientation.signs 3 0x819398439143)) = box27679_15_gram379_run0 := by decide +kernel

private theorem box27679_15_gram379_run : box27679_15_gram378_left.bind (run row27679Orientation.signs 3 0x819398439143) = box27679_15_gram379_run0 :=
  box27679_15_gram379_run0_eq

private def box27679_15_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram379_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
private def box27679_15_gram379_left : Option (Grid 12) := box27679_15_gram379_leftRows.map Grid.ofRows
private theorem box27679_15_gram379_left_eq : splitChild? row27679Orientation.signs box27679_15_gram379_run0 0 0 1 7 (-83442373787960) false = box27679_15_gram379_left := by decide +kernel

private def box27679_15_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram379_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
private def box27679_15_gram379_right : Option (Grid 12) := box27679_15_gram379_rightRows.map Grid.ofRows
private theorem box27679_15_gram379_right_eq : splitChild? row27679Orientation.signs box27679_15_gram379_run0 0 0 1 7 (-83442373787960) true = box27679_15_gram379_right := by decide +kernel

private def box27679_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram379_left.bind (run row27679Orientation.signs 8 0x3270a897b69198717031817397417341))).map Grid.toRows)
private def box27679_15_gram380_run0 : Option (Grid 12) := box27679_15_gram380_run0Rows.map Grid.ofRows
private theorem box27679_15_gram380_run0_eq : (box27679_15_gram379_left.bind (run row27679Orientation.signs 8 0x3270a897b69198717031817397417341)) = box27679_15_gram380_run0 := by decide +kernel

private theorem box27679_15_gram380_run : box27679_15_gram379_left.bind (run row27679Orientation.signs 8 0x3270a897b69198717031817397417341) = box27679_15_gram380_run0 :=
  box27679_15_gram380_run0_eq

private def box27679_15_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram380_run0 0 0 3 4 (147394102926642) false).map Grid.toRows)
private def box27679_15_gram380_left : Option (Grid 12) := box27679_15_gram380_leftRows.map Grid.ofRows
private theorem box27679_15_gram380_left_eq : splitChild? row27679Orientation.signs box27679_15_gram380_run0 0 0 3 4 (147394102926642) false = box27679_15_gram380_left := by decide +kernel

private def box27679_15_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram380_run0 0 0 3 4 (147394102926642) true).map Grid.toRows)
private def box27679_15_gram380_right : Option (Grid 12) := box27679_15_gram380_rightRows.map Grid.ofRows
private theorem box27679_15_gram380_right_eq : splitChild? row27679Orientation.signs box27679_15_gram380_run0 0 0 3 4 (147394102926642) true = box27679_15_gram380_right := by decide +kernel

private def box27679_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram380_left.bind (run row27679Orientation.signs 32 0x75a35471b490327063b9b398a397a19775a3a9739873b68197417031862186b9b198a3976197a387a1878193b083987382738173217380739843914390438043734170414031))).map Grid.toRows)
private def box27679_15_gram381_run0 : Option (Grid 12) := box27679_15_gram381_run0Rows.map Grid.ofRows
private theorem box27679_15_gram381_run0_eq : (box27679_15_gram380_left.bind (run row27679Orientation.signs 32 0x75a35471b490327063b9b398a397a19775a3a9739873b68197417031862186b9b198a3976197a387a1878193b083987382738173217380739843914390438043734170414031)) = box27679_15_gram381_run0 := by decide +kernel

private def box27679_15_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram381_run0.bind (run row27679Orientation.signs 3 0x75a35471b490))).map Grid.toRows)
private def box27679_15_gram381_run32 : Option (Grid 12) := box27679_15_gram381_run32Rows.map Grid.ofRows
private theorem box27679_15_gram381_run32_eq : (box27679_15_gram381_run0.bind (run row27679Orientation.signs 3 0x75a35471b490)) = box27679_15_gram381_run32 := by decide +kernel

private theorem box27679_15_gram381_run : box27679_15_gram380_left.bind (run row27679Orientation.signs 35 0x75a35471b490327063b9b398a397a19775a3a9739873b68197417031862186b9b198a3976197a387a1878193b083987382738173217380739843914390438043734170414031) = box27679_15_gram381_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x75a35471b490327063b9b398a397a19775a3a9739873b68197417031862186b9b198a3976197a387a1878193b083987382738173217380739843914390438043734170414031 box27679_15_gram381_run0_eq (box27679_15_gram381_run32_eq)

private def box27679_15_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram381_run32 0 0 1 7 (-85502604627743) false).map Grid.toRows)
private def box27679_15_gram381_left : Option (Grid 12) := box27679_15_gram381_leftRows.map Grid.ofRows
private theorem box27679_15_gram381_left_eq : splitChild? row27679Orientation.signs box27679_15_gram381_run32 0 0 1 7 (-85502604627743) false = box27679_15_gram381_left := by decide +kernel

private def box27679_15_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram381_run32 0 0 1 7 (-85502604627743) true).map Grid.toRows)
private def box27679_15_gram381_right : Option (Grid 12) := box27679_15_gram381_rightRows.map Grid.ofRows
private theorem box27679_15_gram381_right_eq : splitChild? row27679Orientation.signs box27679_15_gram381_run32 0 0 1 7 (-85502604627743) true = box27679_15_gram381_right := by decide +kernel

private def box27679_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram381_left.bind (run row27679Orientation.signs 32 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270327086b963b9b398a397a1976197a387a187a087759661a5a095b184b08475a39873a67381732173a07380737632a87195718471547132719741734153417031))).map Grid.toRows)
private def box27679_15_gram382_run0 : Option (Grid 12) := box27679_15_gram382_run0Rows.map Grid.ofRows
private theorem box27679_15_gram382_run0_eq : (box27679_15_gram381_left.bind (run row27679Orientation.signs 32 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270327086b963b9b398a397a1976197a387a187a087759661a5a095b184b08475a39873a67381732173a07380737632a87195718471547132719741734153417031)) = box27679_15_gram382_run0 := by decide +kernel

private def box27679_15_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram382_run0.bind (run row27679Orientation.signs 32 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270))).map Grid.toRows)
private def box27679_15_gram382_run32 : Option (Grid 12) := box27679_15_gram382_run32Rows.map Grid.ofRows
private theorem box27679_15_gram382_run32_eq : (box27679_15_gram382_run0.bind (run row27679Orientation.signs 32 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270)) = box27679_15_gram382_run32 := by decide +kernel

private def box27679_15_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram382_run32.bind (run row27679Orientation.signs 25 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a7))).map Grid.toRows)
private def box27679_15_gram382_run64 : Option (Grid 12) := box27679_15_gram382_run64Rows.map Grid.ofRows
private theorem box27679_15_gram382_run64_eq : (box27679_15_gram382_run32.bind (run row27679Orientation.signs 25 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a7)) = box27679_15_gram382_run64 := by decide +kernel

private theorem box27679_15_gram382_run : box27679_15_gram381_left.bind (run row27679Orientation.signs 89 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270327086b963b9b398a397a1976197a387a187a087759661a5a095b184b08475a39873a67381732173a07380737632a87195718471547132719741734153417031) = box27679_15_gram382_run64 :=
  run_from_eq row27679Orientation.signs 32 57 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270327086b963b9b398a397a1976197a387a187a087759661a5a095b184b08475a39873a67381732173a07380737632a87195718471547132719741734153417031 box27679_15_gram382_run0_eq (run_from_eq row27679Orientation.signs 32 25 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270 box27679_15_gram382_run32_eq (box27679_15_gram382_run64_eq))

def box27679_15_gram382 : Tree 12 := .close 89 0x918797a698b576a5a695a96585b475a3a673b5a2a3527632b281b57195718571547163715371b2613261a9b0b4903270b5a76197a287a087b7967596529661a57695a095a165b184b08475a3b193b683a673867382735273217380737632b781a87195718471826153417031a9b0b4909270327086b963b9b398a397a1976197a387a187a087759661a5a095b184b08475a39873a67381732173a07380737632a87195718471547132719741734153417031
private theorem box27679_15_gram382_checked : box27679_15_gram382.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram381_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram382_run (by decide +kernel)

private def box27679_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram381_right.bind (run row27679Orientation.signs 32 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5a16575a3a673827376327681a8719571826170319270327086b963b9b398a397a1976197a387a18761a59873a6735273817321737632a8719741734153417031))).map Grid.toRows)
private def box27679_15_gram383_run0 : Option (Grid 12) := box27679_15_gram383_run0Rows.map Grid.ofRows
private theorem box27679_15_gram383_run0_eq : (box27679_15_gram381_right.bind (run row27679Orientation.signs 32 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5a16575a3a673827376327681a8719571826170319270327086b963b9b398a397a1976197a387a18761a59873a6735273817321737632a8719741734153417031)) = box27679_15_gram383_run0 := by decide +kernel

private def box27679_15_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram383_run0.bind (run row27679Orientation.signs 19 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5))).map Grid.toRows)
private def box27679_15_gram383_run32 : Option (Grid 12) := box27679_15_gram383_run32Rows.map Grid.ofRows
private theorem box27679_15_gram383_run32_eq : (box27679_15_gram383_run0.bind (run row27679Orientation.signs 19 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5)) = box27679_15_gram383_run32 := by decide +kernel

private theorem box27679_15_gram383_run : box27679_15_gram381_right.bind (run row27679Orientation.signs 51 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5a16575a3a673827376327681a8719571826170319270327086b963b9b398a397a1976197a387a18761a59873a6735273817321737632a8719741734153417031) = box27679_15_gram383_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5a16575a3a673827376327681a8719571826170319270327086b963b9b398a397a1976197a387a18761a59873a6735273817321737632a8719741734153417031 box27679_15_gram383_run0_eq (box27679_15_gram383_run32_eq)

def box27679_15_gram383 : Tree 12 := .close 51 0x109661a56094a6736072a352763276816471637153713261643132706197a2877596529661a5a16575a3a673827376327681a8719571826170319270327086b963b9b398a397a1976197a387a18761a59873a6735273817321737632a8719741734153417031
private theorem box27679_15_gram383_checked : box27679_15_gram383.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram381_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram383_run (by decide +kernel)

def box27679_15_gram381 : Tree 12 := .split 35 0x75a35471b490327063b9b398a397a19775a3a9739873b68197417031862186b9b198a3976197a387a1878193b083987382738173217380739843914390438043734170414031 1 7 (-85502604627743) box27679_15_gram382 box27679_15_gram383
private theorem box27679_15_gram381_checked : box27679_15_gram381.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram380_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram381_run box27679_15_gram381_left_eq box27679_15_gram381_right_eq box27679_15_gram382_checked box27679_15_gram383_checked

private def box27679_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram380_right.bind (run row27679Orientation.signs 32 0x75a3753254715341529675a35273957154719270327063b9b3986497a397a19775a3a9739873b681974170318621b49086b9b198a3976197a387b1938193b08398738273817321738073984391439043763273414031))).map Grid.toRows)
private def box27679_15_gram384_run0 : Option (Grid 12) := box27679_15_gram384_run0Rows.map Grid.ofRows
private theorem box27679_15_gram384_run0_eq : (box27679_15_gram380_right.bind (run row27679Orientation.signs 32 0x75a3753254715341529675a35273957154719270327063b9b3986497a397a19775a3a9739873b681974170318621b49086b9b198a3976197a387b1938193b08398738273817321738073984391439043763273414031)) = box27679_15_gram384_run0 := by decide +kernel

private def box27679_15_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram384_run0.bind (run row27679Orientation.signs 11 0x75a3753254715341529675a352739571547192703270))).map Grid.toRows)
private def box27679_15_gram384_run32 : Option (Grid 12) := box27679_15_gram384_run32Rows.map Grid.ofRows
private theorem box27679_15_gram384_run32_eq : (box27679_15_gram384_run0.bind (run row27679Orientation.signs 11 0x75a3753254715341529675a352739571547192703270)) = box27679_15_gram384_run32 := by decide +kernel

private theorem box27679_15_gram384_run : box27679_15_gram380_right.bind (run row27679Orientation.signs 43 0x75a3753254715341529675a35273957154719270327063b9b3986497a397a19775a3a9739873b681974170318621b49086b9b198a3976197a387b1938193b08398738273817321738073984391439043763273414031) = box27679_15_gram384_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x75a3753254715341529675a35273957154719270327063b9b3986497a397a19775a3a9739873b681974170318621b49086b9b198a3976197a387b1938193b08398738273817321738073984391439043763273414031 box27679_15_gram384_run0_eq (box27679_15_gram384_run32_eq)

private def box27679_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram384_run32 0 0 1 7 (-85502604627743) false).map Grid.toRows)
private def box27679_15_gram384_left : Option (Grid 12) := box27679_15_gram384_leftRows.map Grid.ofRows
private theorem box27679_15_gram384_left_eq : splitChild? row27679Orientation.signs box27679_15_gram384_run32 0 0 1 7 (-85502604627743) false = box27679_15_gram384_left := by decide +kernel

private def box27679_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram384_run32 0 0 1 7 (-85502604627743) true).map Grid.toRows)
private def box27679_15_gram384_right : Option (Grid 12) := box27679_15_gram384_rightRows.map Grid.ofRows
private theorem box27679_15_gram384_right_eq : splitChild? row27679Orientation.signs box27679_15_gram384_run32 0 0 1 7 (-85502604627743) true = box27679_15_gram384_right := by decide +kernel

private def box27679_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram384_left.bind (run row27679Orientation.signs 32 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387a187759661a5b68475a39873a673a173817321737632a8719571847154719741734153417031))).map Grid.toRows)
private def box27679_15_gram385_run0 : Option (Grid 12) := box27679_15_gram385_run0Rows.map Grid.ofRows
private theorem box27679_15_gram385_run0_eq : (box27679_15_gram384_left.bind (run row27679Orientation.signs 32 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387a187759661a5b68475a39873a673a173817321737632a8719571847154719741734153417031)) = box27679_15_gram385_run0 := by decide +kernel

private def box27679_15_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram385_run0.bind (run row27679Orientation.signs 27 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a8719571))).map Grid.toRows)
private def box27679_15_gram385_run32 : Option (Grid 12) := box27679_15_gram385_run32Rows.map Grid.ofRows
private theorem box27679_15_gram385_run32_eq : (box27679_15_gram385_run0.bind (run row27679Orientation.signs 27 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a8719571)) = box27679_15_gram385_run32 := by decide +kernel

private theorem box27679_15_gram385_run : box27679_15_gram384_left.bind (run row27679Orientation.signs 59 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387a187759661a5b68475a39873a673a173817321737632a8719571847154719741734153417031) = box27679_15_gram385_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387a187759661a5b68475a39873a673a173817321737632a8719571847154719741734153417031 box27679_15_gram385_run0_eq (box27679_15_gram385_run32_eq)

def box27679_15_gram385 : Tree 12 := .close 59 0x719661a5976575a3a673a3527632957163715371327053a76197a2877596529661a57695a365a16575a3a673827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387a187759661a5b68475a39873a673a173817321737632a8719571847154719741734153417031
private theorem box27679_15_gram385_checked : box27679_15_gram385.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram384_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram385_run (by decide +kernel)

private def box27679_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram384_right.bind (run row27679Orientation.signs 32 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a6738273527376327681a87195715371826170319270327086b963b9b398a397a1976197a387a187759661a5b6849873a673a173817321737632a87195718471974173417031))).map Grid.toRows)
private def box27679_15_gram386_run0 : Option (Grid 12) := box27679_15_gram386_run0Rows.map Grid.ofRows
private theorem box27679_15_gram386_run0_eq : (box27679_15_gram384_right.bind (run row27679Orientation.signs 32 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a6738273527376327681a87195715371826170319270327086b963b9b398a397a1976197a387a187759661a5b6849873a673a173817321737632a87195718471974173417031)) = box27679_15_gram386_run0 := by decide +kernel

private def box27679_15_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram386_run0.bind (run row27679Orientation.signs 29 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a67382735273))).map Grid.toRows)
private def box27679_15_gram386_run32 : Option (Grid 12) := box27679_15_gram386_run32Rows.map Grid.ofRows
private theorem box27679_15_gram386_run32_eq : (box27679_15_gram386_run0.bind (run row27679Orientation.signs 29 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a67382735273)) = box27679_15_gram386_run32 := by decide +kernel

private theorem box27679_15_gram386_run : box27679_15_gram384_right.bind (run row27679Orientation.signs 61 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a6738273527376327681a87195715371826170319270327086b963b9b398a397a1976197a387a187759661a5b6849873a673a173817321737632a87195718471974173417031) = box27679_15_gram386_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a6738273527376327681a87195715371826170319270327086b963b9b398a397a1976197a387a187759661a5b6849873a673a173817321737632a87195718471974173417031 box27679_15_gram386_run0_eq (box27679_15_gram386_run32_eq)

def box27679_15_gram386 : Tree 12 := .close 61 0x1096917661a57695a6759765609475a36072a352763276919571647153716431327053a76197a2877596529661a5a365a16575a3a6738273527376327681a87195715371826170319270327086b963b9b398a397a1976197a387a187759661a5b6849873a673a173817321737632a87195718471974173417031
private theorem box27679_15_gram386_checked : box27679_15_gram386.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram384_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram386_run (by decide +kernel)

def box27679_15_gram384 : Tree 12 := .split 43 0x75a3753254715341529675a35273957154719270327063b9b3986497a397a19775a3a9739873b681974170318621b49086b9b198a3976197a387b1938193b08398738273817321738073984391439043763273414031 1 7 (-85502604627743) box27679_15_gram385 box27679_15_gram386
private theorem box27679_15_gram384_checked : box27679_15_gram384.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram380_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram384_run box27679_15_gram384_left_eq box27679_15_gram384_right_eq box27679_15_gram385_checked box27679_15_gram386_checked

def box27679_15_gram380 : Tree 12 := .split 8 0x3270a897b69198717031817397417341 3 4 (147394102926642) box27679_15_gram381 box27679_15_gram384
private theorem box27679_15_gram380_checked : box27679_15_gram380.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram379_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram380_run box27679_15_gram380_left_eq box27679_15_gram380_right_eq box27679_15_gram381_checked box27679_15_gram384_checked

private def box27679_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram379_right.bind (run row27679Orientation.signs 12 0xa8713270a187b69198717031a897a1978173987197417341))).map Grid.toRows)
private def box27679_15_gram387_run0 : Option (Grid 12) := box27679_15_gram387_run0Rows.map Grid.ofRows
private theorem box27679_15_gram387_run0_eq : (box27679_15_gram379_right.bind (run row27679Orientation.signs 12 0xa8713270a187b69198717031a897a1978173987197417341)) = box27679_15_gram387_run0 := by decide +kernel

private theorem box27679_15_gram387_run : box27679_15_gram379_right.bind (run row27679Orientation.signs 12 0xa8713270a187b69198717031a897a1978173987197417341) = box27679_15_gram387_run0 :=
  box27679_15_gram387_run0_eq

private def box27679_15_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram387_run0 0 0 3 4 (147394102926642) false).map Grid.toRows)
private def box27679_15_gram387_left : Option (Grid 12) := box27679_15_gram387_leftRows.map Grid.ofRows
private theorem box27679_15_gram387_left_eq : splitChild? row27679Orientation.signs box27679_15_gram387_run0 0 0 3 4 (147394102926642) false = box27679_15_gram387_left := by decide +kernel

private def box27679_15_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram387_run0 0 0 3 4 (147394102926642) true).map Grid.toRows)
private def box27679_15_gram387_right : Option (Grid 12) := box27679_15_gram387_rightRows.map Grid.ofRows
private theorem box27679_15_gram387_right_eq : splitChild? row27679Orientation.signs box27679_15_gram387_run0 0 0 3 4 (147394102926642) true = box27679_15_gram387_right := by decide +kernel

private def box27679_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram387_left.bind (run row27679Orientation.signs 28 0x75a35341547175a3327063b9b398a397a1979873b68197417031862186b96197a387a1879873827381732173984391439043763273414031))).map Grid.toRows)
private def box27679_15_gram388_run0 : Option (Grid 12) := box27679_15_gram388_run0Rows.map Grid.ofRows
private theorem box27679_15_gram388_run0_eq : (box27679_15_gram387_left.bind (run row27679Orientation.signs 28 0x75a35341547175a3327063b9b398a397a1979873b68197417031862186b96197a387a1879873827381732173984391439043763273414031)) = box27679_15_gram388_run0 := by decide +kernel

private theorem box27679_15_gram388_run : box27679_15_gram387_left.bind (run row27679Orientation.signs 28 0x75a35341547175a3327063b9b398a397a1979873b68197417031862186b96197a387a1879873827381732173984391439043763273414031) = box27679_15_gram388_run0 :=
  box27679_15_gram388_run0_eq

private def box27679_15_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram388_run0 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27679_15_gram388_left : Option (Grid 12) := box27679_15_gram388_leftRows.map Grid.ofRows
private theorem box27679_15_gram388_left_eq : splitChild? row27679Orientation.signs box27679_15_gram388_run0 0 0 1 7 (-81382142948177) false = box27679_15_gram388_left := by decide +kernel

private def box27679_15_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram388_run0 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27679_15_gram388_right : Option (Grid 12) := box27679_15_gram388_rightRows.map Grid.ofRows
private theorem box27679_15_gram388_right_eq : splitChild? row27679Orientation.signs box27679_15_gram388_run0 0 0 1 7 (-81382142948177) true = box27679_15_gram388_right := by decide +kernel

private def box27679_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram388_left.bind (run row27679Orientation.signs 32 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a6738273527321737632a871957153718261534170319270327086b963b9b398a3976197a387a187759661a575a39873a67381732173763295715471974173417031))).map Grid.toRows)
private def box27679_15_gram389_run0 : Option (Grid 12) := box27679_15_gram389_run0Rows.map Grid.ofRows
private theorem box27679_15_gram389_run0_eq : (box27679_15_gram388_left.bind (run row27679Orientation.signs 32 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a6738273527321737632a871957153718261534170319270327086b963b9b398a3976197a387a187759661a575a39873a67381732173763295715471974173417031)) = box27679_15_gram389_run0 := by decide +kernel

private def box27679_15_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram389_run0.bind (run row27679Orientation.signs 24 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a673))).map Grid.toRows)
private def box27679_15_gram389_run32 : Option (Grid 12) := box27679_15_gram389_run32Rows.map Grid.ofRows
private theorem box27679_15_gram389_run32_eq : (box27679_15_gram389_run0.bind (run row27679Orientation.signs 24 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a673)) = box27679_15_gram389_run32 := by decide +kernel

private theorem box27679_15_gram389_run : box27679_15_gram388_left.bind (run row27679Orientation.signs 56 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a6738273527321737632a871957153718261534170319270327086b963b9b398a3976197a387a187759661a575a39873a67381732173763295715471974173417031) = box27679_15_gram389_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a6738273527321737632a871957153718261534170319270327086b963b9b398a3976197a387a187759661a575a39873a67381732173763295715471974173417031 box27679_15_gram389_run0_eq (box27679_15_gram389_run32_eq)

def box27679_15_gram389 : Tree 12 := .close 56 0x927676959275976575a352a3a273a3527632957153713261327053a76197a2877596529661a57695a365a16575a3a6738273527321737632a871957153718261534170319270327086b963b9b398a3976197a387a187759661a575a39873a67381732173763295715471974173417031
private theorem box27679_15_gram389_checked : box27679_15_gram389.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram388_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram389_run (by decide +kernel)

private def box27679_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram388_right.bind (run row27679Orientation.signs 25 0x1063637260727691619761a56083a6738073763276817031327086b963b9b398a397a1976197a18798738173974173417031))).map Grid.toRows)
private def box27679_15_gram390_run0 : Option (Grid 12) := box27679_15_gram390_run0Rows.map Grid.ofRows
private theorem box27679_15_gram390_run0_eq : (box27679_15_gram388_right.bind (run row27679Orientation.signs 25 0x1063637260727691619761a56083a6738073763276817031327086b963b9b398a397a1976197a18798738173974173417031)) = box27679_15_gram390_run0 := by decide +kernel

private theorem box27679_15_gram390_run : box27679_15_gram388_right.bind (run row27679Orientation.signs 25 0x1063637260727691619761a56083a6738073763276817031327086b963b9b398a397a1976197a18798738173974173417031) = box27679_15_gram390_run0 :=
  box27679_15_gram390_run0_eq

def box27679_15_gram390 : Tree 12 := .close 25 0x1063637260727691619761a56083a6738073763276817031327086b963b9b398a397a1976197a18798738173974173417031
private theorem box27679_15_gram390_checked : box27679_15_gram390.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram388_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram390_run (by decide +kernel)

def box27679_15_gram388 : Tree 12 := .split 28 0x75a35341547175a3327063b9b398a397a1979873b68197417031862186b96197a387a1879873827381732173984391439043763273414031 1 7 (-81382142948177) box27679_15_gram389 box27679_15_gram390
private theorem box27679_15_gram388_checked : box27679_15_gram388.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram387_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram388_run box27679_15_gram388_left_eq box27679_15_gram388_right_eq box27679_15_gram389_checked box27679_15_gram390_checked

private def box27679_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram387_right.bind (run row27679Orientation.signs 28 0x75a375325341529652739571547175a3b78186219270327086b9a3976197b184987397417031a38782738173217391439043763273414031))).map Grid.toRows)
private def box27679_15_gram391_run0 : Option (Grid 12) := box27679_15_gram391_run0Rows.map Grid.ofRows
private theorem box27679_15_gram391_run0_eq : (box27679_15_gram387_right.bind (run row27679Orientation.signs 28 0x75a375325341529652739571547175a3b78186219270327086b9a3976197b184987397417031a38782738173217391439043763273414031)) = box27679_15_gram391_run0 := by decide +kernel

private theorem box27679_15_gram391_run : box27679_15_gram387_right.bind (run row27679Orientation.signs 28 0x75a375325341529652739571547175a3b78186219270327086b9a3976197b184987397417031a38782738173217391439043763273414031) = box27679_15_gram391_run0 :=
  box27679_15_gram391_run0_eq

private def box27679_15_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram391_run0 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27679_15_gram391_left : Option (Grid 12) := box27679_15_gram391_leftRows.map Grid.ofRows
private theorem box27679_15_gram391_left_eq : splitChild? row27679Orientation.signs box27679_15_gram391_run0 0 0 1 7 (-81382142948177) false = box27679_15_gram391_left := by decide +kernel

private def box27679_15_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram391_run0 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27679_15_gram391_right : Option (Grid 12) := box27679_15_gram391_rightRows.map Grid.ofRows
private theorem box27679_15_gram391_right_eq : splitChild? row27679Orientation.signs box27679_15_gram391_run0 0 0 1 7 (-81382142948177) true = box27679_15_gram391_right := by decide +kernel

private def box27679_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram391_left.bind (run row27679Orientation.signs 32 0x976575a3a352763295715371327053a7a28775965296769575a3827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387759661a575a39873a673a173817321737632b671957154715371974173417031))).map Grid.toRows)
private def box27679_15_gram392_run0 : Option (Grid 12) := box27679_15_gram392_run0Rows.map Grid.ofRows
private theorem box27679_15_gram392_run0_eq : (box27679_15_gram391_left.bind (run row27679Orientation.signs 32 0x976575a3a352763295715371327053a7a28775965296769575a3827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387759661a575a39873a673a173817321737632b671957154715371974173417031)) = box27679_15_gram392_run0 := by decide +kernel

private def box27679_15_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram392_run0.bind (run row27679Orientation.signs 15 0x976575a3a352763295715371327053a7a28775965296769575a382735273))).map Grid.toRows)
private def box27679_15_gram392_run32 : Option (Grid 12) := box27679_15_gram392_run32Rows.map Grid.ofRows
private theorem box27679_15_gram392_run32_eq : (box27679_15_gram392_run0.bind (run row27679Orientation.signs 15 0x976575a3a352763295715371327053a7a28775965296769575a382735273)) = box27679_15_gram392_run32 := by decide +kernel

private theorem box27679_15_gram392_run : box27679_15_gram391_left.bind (run row27679Orientation.signs 47 0x976575a3a352763295715371327053a7a28775965296769575a3827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387759661a575a39873a673a173817321737632b671957154715371974173417031) = box27679_15_gram392_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x976575a3a352763295715371327053a7a28775965296769575a3827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387759661a575a39873a673a173817321737632b671957154715371974173417031 box27679_15_gram392_run0_eq (box27679_15_gram392_run32_eq)

def box27679_15_gram392 : Tree 12 := .close 47 0x976575a3a352763295715371327053a7a28775965296769575a3827352737632a871957153718261534170319270327086b963b9b398a397a1976197a387759661a575a39873a673a173817321737632b671957154715371974173417031
private theorem box27679_15_gram392_checked : box27679_15_gram392.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram391_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram392_run (by decide +kernel)

private def box27679_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram391_right.bind (run row27679Orientation.signs 25 0x10636372607276916391619761a57695a16575a3a6737632327063b9b398a397a387a18798738173b6719571974173417031))).map Grid.toRows)
private def box27679_15_gram393_run0 : Option (Grid 12) := box27679_15_gram393_run0Rows.map Grid.ofRows
private theorem box27679_15_gram393_run0_eq : (box27679_15_gram391_right.bind (run row27679Orientation.signs 25 0x10636372607276916391619761a57695a16575a3a6737632327063b9b398a397a387a18798738173b6719571974173417031)) = box27679_15_gram393_run0 := by decide +kernel

private theorem box27679_15_gram393_run : box27679_15_gram391_right.bind (run row27679Orientation.signs 25 0x10636372607276916391619761a57695a16575a3a6737632327063b9b398a397a387a18798738173b6719571974173417031) = box27679_15_gram393_run0 :=
  box27679_15_gram393_run0_eq

def box27679_15_gram393 : Tree 12 := .close 25 0x10636372607276916391619761a57695a16575a3a6737632327063b9b398a397a387a18798738173b6719571974173417031
private theorem box27679_15_gram393_checked : box27679_15_gram393.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram391_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram393_run (by decide +kernel)

def box27679_15_gram391 : Tree 12 := .split 28 0x75a375325341529652739571547175a3b78186219270327086b9a3976197b184987397417031a38782738173217391439043763273414031 1 7 (-81382142948177) box27679_15_gram392 box27679_15_gram393
private theorem box27679_15_gram391_checked : box27679_15_gram391.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram387_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram391_run box27679_15_gram391_left_eq box27679_15_gram391_right_eq box27679_15_gram392_checked box27679_15_gram393_checked

def box27679_15_gram387 : Tree 12 := .split 12 0xa8713270a187b69198717031a897a1978173987197417341 3 4 (147394102926642) box27679_15_gram388 box27679_15_gram391
private theorem box27679_15_gram387_checked : box27679_15_gram387.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram379_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram387_run box27679_15_gram387_left_eq box27679_15_gram387_right_eq box27679_15_gram388_checked box27679_15_gram391_checked

def box27679_15_gram379 : Tree 12 := .split 3 0x819398439143 1 7 (-83442373787960) box27679_15_gram380 box27679_15_gram387
theorem box27679_15_gram379_checked : box27679_15_gram379.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram378_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram379_run box27679_15_gram379_left_eq box27679_15_gram379_right_eq box27679_15_gram380_checked box27679_15_gram387_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
