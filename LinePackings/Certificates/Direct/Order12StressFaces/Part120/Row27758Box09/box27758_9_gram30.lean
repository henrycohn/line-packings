module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09.Bounds

/-! # Gram checks for row 27758 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_9_gram30_run : box27758_9_gram29_left.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram29_left :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram29_left

private def box27758_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram29_left 0 0 1 9 (91263687569168) false).map Grid.toRows)
private def box27758_9_gram30_left : Option (Grid 12) := box27758_9_gram30_leftRows.map Grid.ofRows
private theorem box27758_9_gram30_left_eq : splitChild? row27758Orientation.signs box27758_9_gram29_left 0 0 1 9 (91263687569168) false = box27758_9_gram30_left := by decide +kernel

private def box27758_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram29_left 0 0 1 9 (91263687569168) true).map Grid.toRows)
private def box27758_9_gram30_right : Option (Grid 12) := box27758_9_gram30_rightRows.map Grid.ofRows
private theorem box27758_9_gram30_right_eq : splitChild? row27758Orientation.signs box27758_9_gram29_left 0 0 1 9 (91263687569168) true = box27758_9_gram30_right := by decide +kernel

private def box27758_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram30_left.bind (run row27758Orientation.signs 12 0x409660949053607295407694705475915391509140919741))).map Grid.toRows)
private def box27758_9_gram31_run0 : Option (Grid 12) := box27758_9_gram31_run0Rows.map Grid.ofRows
private theorem box27758_9_gram31_run0_eq : (box27758_9_gram30_left.bind (run row27758Orientation.signs 12 0x409660949053607295407694705475915391509140919741)) = box27758_9_gram31_run0 := by decide +kernel

private theorem box27758_9_gram31_run : box27758_9_gram30_left.bind (run row27758Orientation.signs 12 0x409660949053607295407694705475915391509140919741) = box27758_9_gram31_run0 :=
  box27758_9_gram31_run0_eq

def box27758_9_gram31 : Tree 12 := .close 12 0x409660949053607295407694705475915391509140919741
private theorem box27758_9_gram31_checked : box27758_9_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram31_run (by decide +kernel)

private def box27758_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram30_right.bind (run row27758Orientation.signs 4 0x5341403181934391))).map Grid.toRows)
private def box27758_9_gram32_run0 : Option (Grid 12) := box27758_9_gram32_run0Rows.map Grid.ofRows
private theorem box27758_9_gram32_run0_eq : (box27758_9_gram30_right.bind (run row27758Orientation.signs 4 0x5341403181934391)) = box27758_9_gram32_run0 := by decide +kernel

private theorem box27758_9_gram32_run : box27758_9_gram30_right.bind (run row27758Orientation.signs 4 0x5341403181934391) = box27758_9_gram32_run0 :=
  box27758_9_gram32_run0_eq

private def box27758_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram32_run0 0 0 4 6 (-95040150798001) false).map Grid.toRows)
private def box27758_9_gram32_left : Option (Grid 12) := box27758_9_gram32_leftRows.map Grid.ofRows
private theorem box27758_9_gram32_left_eq : splitChild? row27758Orientation.signs box27758_9_gram32_run0 0 0 4 6 (-95040150798001) false = box27758_9_gram32_left := by decide +kernel

private def box27758_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram32_run0 0 0 4 6 (-95040150798001) true).map Grid.toRows)
private def box27758_9_gram32_right : Option (Grid 12) := box27758_9_gram32_rightRows.map Grid.ofRows
private theorem box27758_9_gram32_right_eq : splitChild? row27758Orientation.signs box27758_9_gram32_run0 0 0 4 6 (-95040150798001) true = box27758_9_gram32_right := by decide +kernel

private def box27758_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram32_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_9_gram33_run0 : Option (Grid 12) := box27758_9_gram33_run0Rows.map Grid.ofRows
private theorem box27758_9_gram33_run0_eq : (box27758_9_gram32_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_9_gram33_run0 := by decide +kernel

private theorem box27758_9_gram33_run : box27758_9_gram32_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_9_gram33_run0 :=
  box27758_9_gram33_run0_eq

private def box27758_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram33_run0 0 0 1 9 (110633446675613) false).map Grid.toRows)
private def box27758_9_gram33_left : Option (Grid 12) := box27758_9_gram33_leftRows.map Grid.ofRows
private theorem box27758_9_gram33_left_eq : splitChild? row27758Orientation.signs box27758_9_gram33_run0 0 0 1 9 (110633446675613) false = box27758_9_gram33_left := by decide +kernel

private def box27758_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram33_run0 0 0 1 9 (110633446675613) true).map Grid.toRows)
private def box27758_9_gram33_right : Option (Grid 12) := box27758_9_gram33_rightRows.map Grid.ofRows
private theorem box27758_9_gram33_right_eq : splitChild? row27758Orientation.signs box27758_9_gram33_run0 0 0 1 9 (110633446675613) true = box27758_9_gram33_right := by decide +kernel

private def box27758_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram33_left.bind (run row27758Orientation.signs 11 0x70547062403176946094905375914391509197419541))).map Grid.toRows)
private def box27758_9_gram34_run0 : Option (Grid 12) := box27758_9_gram34_run0Rows.map Grid.ofRows
private theorem box27758_9_gram34_run0_eq : (box27758_9_gram33_left.bind (run row27758Orientation.signs 11 0x70547062403176946094905375914391509197419541)) = box27758_9_gram34_run0 := by decide +kernel

private theorem box27758_9_gram34_run : box27758_9_gram33_left.bind (run row27758Orientation.signs 11 0x70547062403176946094905375914391509197419541) = box27758_9_gram34_run0 :=
  box27758_9_gram34_run0_eq

def box27758_9_gram34 : Tree 12 := .close 11 0x70547062403176946094905375914391509197419541
private theorem box27758_9_gram34_checked : box27758_9_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram34_run (by decide +kernel)

private def box27758_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram33_right.bind (run row27758Orientation.signs 32 0x7694719497646072706297417694719497649741762071949764607270627620769460727062974176947194976497417620719497646072706276207694705497417541719497647620705475919764706276206094a16470549053759153415041403161948193439150919541))).map Grid.toRows)
private def box27758_9_gram35_run0 : Option (Grid 12) := box27758_9_gram35_run0Rows.map Grid.ofRows
private theorem box27758_9_gram35_run0_eq : (box27758_9_gram33_right.bind (run row27758Orientation.signs 32 0x7694719497646072706297417694719497649741762071949764607270627620769460727062974176947194976497417620719497646072706276207694705497417541719497647620705475919764706276206094a16470549053759153415041403161948193439150919541)) = box27758_9_gram35_run0 := by decide +kernel

private def box27758_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram35_run0.bind (run row27758Orientation.signs 23 0x76947194976460727062974176947194976497417620719497646072706276207694607270629741769471949764))).map Grid.toRows)
private def box27758_9_gram35_run32 : Option (Grid 12) := box27758_9_gram35_run32Rows.map Grid.ofRows
private theorem box27758_9_gram35_run32_eq : (box27758_9_gram35_run0.bind (run row27758Orientation.signs 23 0x76947194976460727062974176947194976497417620719497646072706276207694607270629741769471949764)) = box27758_9_gram35_run32 := by decide +kernel

private theorem box27758_9_gram35_run : box27758_9_gram33_right.bind (run row27758Orientation.signs 55 0x7694719497646072706297417694719497649741762071949764607270627620769460727062974176947194976497417620719497646072706276207694705497417541719497647620705475919764706276206094a16470549053759153415041403161948193439150919541) = box27758_9_gram35_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0x7694719497646072706297417694719497649741762071949764607270627620769460727062974176947194976497417620719497646072706276207694705497417541719497647620705475919764706276206094a16470549053759153415041403161948193439150919541 box27758_9_gram35_run0_eq (box27758_9_gram35_run32_eq)

private def box27758_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram35_run32 0 0 4 6 (-106284359938985) false).map Grid.toRows)
private def box27758_9_gram35_left : Option (Grid 12) := box27758_9_gram35_leftRows.map Grid.ofRows
private theorem box27758_9_gram35_left_eq : splitChild? row27758Orientation.signs box27758_9_gram35_run32 0 0 4 6 (-106284359938985) false = box27758_9_gram35_left := by decide +kernel

private def box27758_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram35_run32 0 0 4 6 (-106284359938985) true).map Grid.toRows)
private def box27758_9_gram35_right : Option (Grid 12) := box27758_9_gram35_rightRows.map Grid.ofRows
private theorem box27758_9_gram35_right_eq : splitChild? row27758Orientation.signs box27758_9_gram35_run32 0 0 4 6 (-106284359938985) true = box27758_9_gram35_right := by decide +kernel

private def box27758_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram35_left.bind (run row27758Orientation.signs 4 0x4096609460727641))).map Grid.toRows)
private def box27758_9_gram36_run0 : Option (Grid 12) := box27758_9_gram36_run0Rows.map Grid.ofRows
private theorem box27758_9_gram36_run0_eq : (box27758_9_gram35_left.bind (run row27758Orientation.signs 4 0x4096609460727641)) = box27758_9_gram36_run0 := by decide +kernel

private theorem box27758_9_gram36_run : box27758_9_gram35_left.bind (run row27758Orientation.signs 4 0x4096609460727641) = box27758_9_gram36_run0 :=
  box27758_9_gram36_run0_eq

def box27758_9_gram36 : Tree 12 := .close 4 0x4096609460727641
private theorem box27758_9_gram36_checked : box27758_9_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram36_run (by decide +kernel)

private def box27758_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram35_right.bind (run row27758Orientation.signs 20 0xa062a28182718261a06187412160a165719461946094657461749764607286718271874175417620))).map Grid.toRows)
private def box27758_9_gram37_run0 : Option (Grid 12) := box27758_9_gram37_run0Rows.map Grid.ofRows
private theorem box27758_9_gram37_run0_eq : (box27758_9_gram35_right.bind (run row27758Orientation.signs 20 0xa062a28182718261a06187412160a165719461946094657461749764607286718271874175417620)) = box27758_9_gram37_run0 := by decide +kernel

private theorem box27758_9_gram37_run : box27758_9_gram35_right.bind (run row27758Orientation.signs 20 0xa062a28182718261a06187412160a165719461946094657461749764607286718271874175417620) = box27758_9_gram37_run0 :=
  box27758_9_gram37_run0_eq

def box27758_9_gram37 : Tree 12 := .close 20 0xa062a28182718261a06187412160a165719461946094657461749764607286718271874175417620
private theorem box27758_9_gram37_checked : box27758_9_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram37_run (by decide +kernel)

def box27758_9_gram35 : Tree 12 := .split 55 0x7694719497646072706297417694719497649741762071949764607270627620769460727062974176947194976497417620719497646072706276207694705497417541719497647620705475919764706276206094a16470549053759153415041403161948193439150919541 4 6 (-106284359938985) box27758_9_gram36 box27758_9_gram37
private theorem box27758_9_gram35_checked : box27758_9_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram35_run box27758_9_gram35_left_eq box27758_9_gram35_right_eq box27758_9_gram36_checked box27758_9_gram37_checked

def box27758_9_gram33 : Tree 12 := .split 1 0x9764 1 9 (110633446675613) box27758_9_gram34 box27758_9_gram35
private theorem box27758_9_gram33_checked : box27758_9_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram33_run box27758_9_gram33_left_eq box27758_9_gram33_right_eq box27758_9_gram34_checked box27758_9_gram35_checked

private theorem box27758_9_gram38_run : box27758_9_gram32_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram32_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram32_right

private def box27758_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram32_right 0 0 1 9 (110633446675613) false).map Grid.toRows)
private def box27758_9_gram38_left : Option (Grid 12) := box27758_9_gram38_leftRows.map Grid.ofRows
private theorem box27758_9_gram38_left_eq : splitChild? row27758Orientation.signs box27758_9_gram32_right 0 0 1 9 (110633446675613) false = box27758_9_gram38_left := by decide +kernel

private def box27758_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram32_right 0 0 1 9 (110633446675613) true).map Grid.toRows)
private def box27758_9_gram38_right : Option (Grid 12) := box27758_9_gram38_rightRows.map Grid.ofRows
private theorem box27758_9_gram38_right_eq : splitChild? row27758Orientation.signs box27758_9_gram32_right 0 0 1 9 (110633446675613) true = box27758_9_gram38_right := by decide +kernel

private def box27758_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram38_left.bind (run row27758Orientation.signs 32 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a676947194657497646072706297417620769471946094976490536072706297418541849095407620769471947094976480919741762071947094976470547620759470946094976470548593905375919540762070946094976470549053759184919781534140317620619470946094705481939053759143915091978197419541))).map Grid.toRows)
private def box27758_9_gram39_run0 : Option (Grid 12) := box27758_9_gram39_run0Rows.map Grid.ofRows
private theorem box27758_9_gram39_run0_eq : (box27758_9_gram38_left.bind (run row27758Orientation.signs 32 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a676947194657497646072706297417620769471946094976490536072706297418541849095407620769471947094976480919741762071947094976470547620759470946094976470548593905375919540762070946094976470549053759184919781534140317620619470946094705481939053759143915091978197419541)) = box27758_9_gram39_run0 := by decide +kernel

private def box27758_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram39_run0.bind (run row27758Orientation.signs 32 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a6769471946574976460727062974176207694719460949764905360727062974185418490954076207694719470949764809197417620719470949764705476207594))).map Grid.toRows)
private def box27758_9_gram39_run32 : Option (Grid 12) := box27758_9_gram39_run32Rows.map Grid.ofRows
private theorem box27758_9_gram39_run32_eq : (box27758_9_gram39_run0.bind (run row27758Orientation.signs 32 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a6769471946574976460727062974176207694719460949764905360727062974185418490954076207694719470949764809197417620719470949764705476207594)) = box27758_9_gram39_run32 := by decide +kernel

private def box27758_9_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram39_run32.bind (run row27758Orientation.signs 32 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a67694))).map Grid.toRows)
private def box27758_9_gram39_run64 : Option (Grid 12) := box27758_9_gram39_run64Rows.map Grid.ofRows
private theorem box27758_9_gram39_run64_eq : (box27758_9_gram39_run32.bind (run row27758Orientation.signs 32 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a67694)) = box27758_9_gram39_run64 := by decide +kernel

private def box27758_9_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram39_run64.bind (run row27758Orientation.signs 23 0x76947194976473645273607276327391974132507694719497647364527376327391974132507194976473645273))).map Grid.toRows)
private def box27758_9_gram39_run96 : Option (Grid 12) := box27758_9_gram39_run96Rows.map Grid.ofRows
private theorem box27758_9_gram39_run96_eq : (box27758_9_gram39_run64.bind (run row27758Orientation.signs 23 0x76947194976473645273607276327391974132507694719497647364527376327391974132507194976473645273)) = box27758_9_gram39_run96 := by decide +kernel

private theorem box27758_9_gram39_run : box27758_9_gram38_left.bind (run row27758Orientation.signs 119 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a676947194657497646072706297417620769471946094976490536072706297418541849095407620769471947094976480919741762071947094976470547620759470946094976470548593905375919540762070946094976470549053759184919781534140317620619470946094705481939053759143915091978197419541) = box27758_9_gram39_run96 :=
  run_from_eq row27758Orientation.signs 32 87 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a676947194657497646072706297417620769471946094976490536072706297418541849095407620769471947094976480919741762071947094976470547620759470946094976470548593905375919540762070946094976470549053759184919781534140317620619470946094705481939053759143915091978197419541 box27758_9_gram39_run0_eq (run_from_eq row27758Orientation.signs 32 55 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a6769471946574976460727062974176207694719460949764905360727062974185418490954076207694719470949764809197417620719470949764705476207594 box27758_9_gram39_run32_eq (run_from_eq row27758Orientation.signs 32 23 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a67694 box27758_9_gram39_run64_eq (box27758_9_gram39_run96_eq)))

private def box27758_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram39_run96 0 0 4 6 (-83795941657017) false).map Grid.toRows)
private def box27758_9_gram39_left : Option (Grid 12) := box27758_9_gram39_leftRows.map Grid.ofRows
private theorem box27758_9_gram39_left_eq : splitChild? row27758Orientation.signs box27758_9_gram39_run96 0 0 4 6 (-83795941657017) false = box27758_9_gram39_left := by decide +kernel

private def box27758_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram39_run96 0 0 4 6 (-83795941657017) true).map Grid.toRows)
private def box27758_9_gram39_right : Option (Grid 12) := box27758_9_gram39_rightRows.map Grid.ofRows
private theorem box27758_9_gram39_right_eq : splitChild? row27758Orientation.signs box27758_9_gram39_run96 0 0 4 6 (-83795941657017) true = box27758_9_gram39_right := by decide +kernel

private def box27758_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram39_left.bind (run row27758Orientation.signs 3 0x706276946094))).map Grid.toRows)
private def box27758_9_gram40_run0 : Option (Grid 12) := box27758_9_gram40_run0Rows.map Grid.ofRows
private theorem box27758_9_gram40_run0_eq : (box27758_9_gram39_left.bind (run row27758Orientation.signs 3 0x706276946094)) = box27758_9_gram40_run0 := by decide +kernel

private theorem box27758_9_gram40_run : box27758_9_gram39_left.bind (run row27758Orientation.signs 3 0x706276946094) = box27758_9_gram40_run0 :=
  box27758_9_gram40_run0_eq

def box27758_9_gram40 : Tree 12 := .close 3 0x706276946094
private theorem box27758_9_gram40_checked : box27758_9_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram40_run (by decide +kernel)

private def box27758_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram39_right.bind (run row27758Orientation.signs 32 0xa89686a5869565747632a841a950a450325065407395a1657694657461749764a16452736072a06276327391a0619741754132506540a16576947194619460946574976473645273607276327391974132506540))).map Grid.toRows)
private def box27758_9_gram41_run0 : Option (Grid 12) := box27758_9_gram41_run0Rows.map Grid.ofRows
private theorem box27758_9_gram41_run0_eq : (box27758_9_gram39_right.bind (run row27758Orientation.signs 32 0xa89686a5869565747632a841a950a450325065407395a1657694657461749764a16452736072a06276327391a0619741754132506540a16576947194619460946574976473645273607276327391974132506540)) = box27758_9_gram41_run0 := by decide +kernel

private def box27758_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram41_run0.bind (run row27758Orientation.signs 10 0xa89686a5869565747632a841a950a45032506540))).map Grid.toRows)
private def box27758_9_gram41_run32 : Option (Grid 12) := box27758_9_gram41_run32Rows.map Grid.ofRows
private theorem box27758_9_gram41_run32_eq : (box27758_9_gram41_run0.bind (run row27758Orientation.signs 10 0xa89686a5869565747632a841a950a45032506540)) = box27758_9_gram41_run32 := by decide +kernel

private theorem box27758_9_gram41_run : box27758_9_gram39_right.bind (run row27758Orientation.signs 42 0xa89686a5869565747632a841a950a450325065407395a1657694657461749764a16452736072a06276327391a0619741754132506540a16576947194619460946574976473645273607276327391974132506540) = box27758_9_gram41_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0xa89686a5869565747632a841a950a450325065407395a1657694657461749764a16452736072a06276327391a0619741754132506540a16576947194619460946574976473645273607276327391974132506540 box27758_9_gram41_run0_eq (box27758_9_gram41_run32_eq)

def box27758_9_gram41 : Tree 12 := .close 42 0xa89686a5869565747632a841a950a450325065407395a1657694657461749764a16452736072a06276327391a0619741754132506540a16576947194619460946574976473645273607276327391974132506540
private theorem box27758_9_gram41_checked : box27758_9_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram41_run (by decide +kernel)

def box27758_9_gram39 : Tree 12 := .split 119 0x7694719497647364527360727632739197413250769471949764736452737632739197413250719497647364527373915260325076207194976473645273526360727062739132506540762052977694719497647364925360727062759152619741927021606540762052a676947194657497646072706297417620769471946094976490536072706297418541849095407620769471947094976480919741762071947094976470547620759470946094976470548593905375919540762070946094976470549053759184919781534140317620619470946094705481939053759143915091978197419541 4 6 (-83795941657017) box27758_9_gram40 box27758_9_gram41
private theorem box27758_9_gram39_checked : box27758_9_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram39_run box27758_9_gram39_left_eq box27758_9_gram39_right_eq box27758_9_gram40_checked box27758_9_gram41_checked

private def box27758_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram38_right.bind (run row27758Orientation.signs 20 0x70547591976476207054759197647620705470946094758485935341403182304391509195419031))).map Grid.toRows)
private def box27758_9_gram42_run0 : Option (Grid 12) := box27758_9_gram42_run0Rows.map Grid.ofRows
private theorem box27758_9_gram42_run0_eq : (box27758_9_gram38_right.bind (run row27758Orientation.signs 20 0x70547591976476207054759197647620705470946094758485935341403182304391509195419031)) = box27758_9_gram42_run0 := by decide +kernel

private theorem box27758_9_gram42_run : box27758_9_gram38_right.bind (run row27758Orientation.signs 20 0x70547591976476207054759197647620705470946094758485935341403182304391509195419031) = box27758_9_gram42_run0 :=
  box27758_9_gram42_run0_eq

private def box27758_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram42_run0 0 0 4 6 (-83795941657017) false).map Grid.toRows)
private def box27758_9_gram42_left : Option (Grid 12) := box27758_9_gram42_leftRows.map Grid.ofRows
private theorem box27758_9_gram42_left_eq : splitChild? row27758Orientation.signs box27758_9_gram42_run0 0 0 4 6 (-83795941657017) false = box27758_9_gram42_left := by decide +kernel

private def box27758_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram42_run0 0 0 4 6 (-83795941657017) true).map Grid.toRows)
private def box27758_9_gram42_right : Option (Grid 12) := box27758_9_gram42_rightRows.map Grid.ofRows
private theorem box27758_9_gram42_right_eq : splitChild? row27758Orientation.signs box27758_9_gram42_run0 0 0 4 6 (-83795941657017) true = box27758_9_gram42_right := by decide +kernel

private def box27758_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram42_left.bind (run row27758Orientation.signs 4 0x7194976476206094))).map Grid.toRows)
private def box27758_9_gram43_run0 : Option (Grid 12) := box27758_9_gram43_run0Rows.map Grid.ofRows
private theorem box27758_9_gram43_run0_eq : (box27758_9_gram42_left.bind (run row27758Orientation.signs 4 0x7194976476206094)) = box27758_9_gram43_run0 := by decide +kernel

private theorem box27758_9_gram43_run : box27758_9_gram42_left.bind (run row27758Orientation.signs 4 0x7194976476206094) = box27758_9_gram43_run0 :=
  box27758_9_gram43_run0_eq

private def box27758_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram43_run0 0 0 1 9 (120318326228836) false).map Grid.toRows)
private def box27758_9_gram43_left : Option (Grid 12) := box27758_9_gram43_leftRows.map Grid.ofRows
private theorem box27758_9_gram43_left_eq : splitChild? row27758Orientation.signs box27758_9_gram43_run0 0 0 1 9 (120318326228836) false = box27758_9_gram43_left := by decide +kernel

private def box27758_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram43_run0 0 0 1 9 (120318326228836) true).map Grid.toRows)
private def box27758_9_gram43_right : Option (Grid 12) := box27758_9_gram43_rightRows.map Grid.ofRows
private theorem box27758_9_gram43_right_eq : splitChild? row27758Orientation.signs box27758_9_gram43_run0 0 0 1 9 (120318326228836) true = box27758_9_gram43_right := by decide +kernel

private def box27758_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram43_left.bind (run row27758Orientation.signs 32 0xa16565746174a1828271a2618261874121608640754065407620a1657194609465749764a16490536072706276415341403176206194609470548193759143918091509195419031))).map Grid.toRows)
private def box27758_9_gram44_run0 : Option (Grid 12) := box27758_9_gram44_run0Rows.map Grid.ofRows
private theorem box27758_9_gram44_run0_eq : (box27758_9_gram43_left.bind (run row27758Orientation.signs 32 0xa16565746174a1828271a2618261874121608640754065407620a1657194609465749764a16490536072706276415341403176206194609470548193759143918091509195419031)) = box27758_9_gram44_run0 := by decide +kernel

private def box27758_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram44_run0.bind (run row27758Orientation.signs 4 0xa16565746174a182))).map Grid.toRows)
private def box27758_9_gram44_run32 : Option (Grid 12) := box27758_9_gram44_run32Rows.map Grid.ofRows
private theorem box27758_9_gram44_run32_eq : (box27758_9_gram44_run0.bind (run row27758Orientation.signs 4 0xa16565746174a182)) = box27758_9_gram44_run32 := by decide +kernel

private theorem box27758_9_gram44_run : box27758_9_gram43_left.bind (run row27758Orientation.signs 36 0xa16565746174a1828271a2618261874121608640754065407620a1657194609465749764a16490536072706276415341403176206194609470548193759143918091509195419031) = box27758_9_gram44_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa16565746174a1828271a2618261874121608640754065407620a1657194609465749764a16490536072706276415341403176206194609470548193759143918091509195419031 box27758_9_gram44_run0_eq (box27758_9_gram44_run32_eq)

def box27758_9_gram44 : Tree 12 := .close 36 0xa16565746174a1828271a2618261874121608640754065407620a1657194609465749764a16490536072706276415341403176206194609470548193759143918091509195419031
private theorem box27758_9_gram44_checked : box27758_9_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram44_run (by decide +kernel)

private def box27758_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram43_right.bind (run row27758Orientation.signs 32 0x41a5a185a184a841a450a1656574a062a461a0617620a1657094609465749764a1647054854140317620659461946094705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_9_gram45_run0 : Option (Grid 12) := box27758_9_gram45_run0Rows.map Grid.ofRows
private theorem box27758_9_gram45_run0_eq : (box27758_9_gram43_right.bind (run row27758Orientation.signs 32 0x41a5a185a184a841a450a1656574a062a461a0617620a1657094609465749764a1647054854140317620659461946094705484938193759143915091974195419031)) = box27758_9_gram45_run0 := by decide +kernel

private def box27758_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram45_run0.bind (run row27758Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box27758_9_gram45_run32 : Option (Grid 12) := box27758_9_gram45_run32Rows.map Grid.ofRows
private theorem box27758_9_gram45_run32_eq : (box27758_9_gram45_run0.bind (run row27758Orientation.signs 1 0x41a5)) = box27758_9_gram45_run32 := by decide +kernel

private theorem box27758_9_gram45_run : box27758_9_gram43_right.bind (run row27758Orientation.signs 33 0x41a5a185a184a841a450a1656574a062a461a0617620a1657094609465749764a1647054854140317620659461946094705484938193759143915091974195419031) = box27758_9_gram45_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x41a5a185a184a841a450a1656574a062a461a0617620a1657094609465749764a1647054854140317620659461946094705484938193759143915091974195419031 box27758_9_gram45_run0_eq (box27758_9_gram45_run32_eq)

def box27758_9_gram45 : Tree 12 := .close 33 0x41a5a185a184a841a450a1656574a062a461a0617620a1657094609465749764a1647054854140317620659461946094705484938193759143915091974195419031
private theorem box27758_9_gram45_checked : box27758_9_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram45_run (by decide +kernel)

def box27758_9_gram43 : Tree 12 := .split 4 0x7194976476206094 1 9 (120318326228836) box27758_9_gram44 box27758_9_gram45
private theorem box27758_9_gram43_checked : box27758_9_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram43_run box27758_9_gram43_left_eq box27758_9_gram43_right_eq box27758_9_gram44_checked box27758_9_gram45_checked

private def box27758_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram42_right.bind (run row27758Orientation.signs 6 0x719497647620709497646094))).map Grid.toRows)
private def box27758_9_gram46_run0 : Option (Grid 12) := box27758_9_gram46_run0Rows.map Grid.ofRows
private theorem box27758_9_gram46_run0_eq : (box27758_9_gram42_right.bind (run row27758Orientation.signs 6 0x719497647620709497646094)) = box27758_9_gram46_run0 := by decide +kernel

private theorem box27758_9_gram46_run : box27758_9_gram42_right.bind (run row27758Orientation.signs 6 0x719497647620709497646094) = box27758_9_gram46_run0 :=
  box27758_9_gram46_run0_eq

private def box27758_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram46_run0 0 0 1 9 (120318326228836) false).map Grid.toRows)
private def box27758_9_gram46_left : Option (Grid 12) := box27758_9_gram46_leftRows.map Grid.ofRows
private theorem box27758_9_gram46_left_eq : splitChild? row27758Orientation.signs box27758_9_gram46_run0 0 0 1 9 (120318326228836) false = box27758_9_gram46_left := by decide +kernel

private def box27758_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram46_run0 0 0 1 9 (120318326228836) true).map Grid.toRows)
private def box27758_9_gram46_right : Option (Grid 12) := box27758_9_gram46_rightRows.map Grid.ofRows
private theorem box27758_9_gram46_right_eq : splitChild? row27758Orientation.signs box27758_9_gram46_run0 0 0 1 9 (120318326228836) true = box27758_9_gram46_right := by decide +kernel

private def box27758_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram46_left.bind (run row27758Orientation.signs 32 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540762052a6a165709460946574527497647364a1647054905397415341403142607620869465946394719461946094705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_9_gram47_run0 : Option (Grid 12) := box27758_9_gram47_run0Rows.map Grid.ofRows
private theorem box27758_9_gram47_run0_eq : (box27758_9_gram46_left.bind (run row27758Orientation.signs 32 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540762052a6a165709460946574527497647364a1647054905397415341403142607620869465946394719461946094705484938193759143915091974195419031)) = box27758_9_gram47_run0 := by decide +kernel

private def box27758_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram47_run0.bind (run row27758Orientation.signs 26 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540))).map Grid.toRows)
private def box27758_9_gram47_run32 : Option (Grid 12) := box27758_9_gram47_run32Rows.map Grid.ofRows
private theorem box27758_9_gram47_run32_eq : (box27758_9_gram47_run0.bind (run row27758Orientation.signs 26 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540)) = box27758_9_gram47_run32 := by decide +kernel

private theorem box27758_9_gram47_run : box27758_9_gram46_left.bind (run row27758Orientation.signs 58 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540762052a6a165709460946574527497647364a1647054905397415341403142607620869465946394719461946094705484938193759143915091974195419031) = box27758_9_gram47_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540762052a6a165709460946574527497647364a1647054905397415341403142607620869465946394719461946094705484938193759143915091974195419031 box27758_9_gram47_run0_eq (box27758_9_gram47_run32_eq)

def box27758_9_gram47 : Tree 12 := .close 58 0xa962a981a2818271a261a84187418490a950a4509250a16571946574976452739253a062809150918261a0615260216032506540762052a6a165709460946574527497647364a1647054905397415341403142607620869465946394719461946094705484938193759143915091974195419031
private theorem box27758_9_gram47_checked : box27758_9_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram47_run (by decide +kernel)

private def box27758_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram46_right.bind (run row27758Orientation.signs 32 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a061325065407620a165709460945274736470548593654342818271826187418541534140312160762086946594639461947094609470548493819375914391509195419031))).map Grid.toRows)
private def box27758_9_gram48_run0 : Option (Grid 12) := box27758_9_gram48_run0Rows.map Grid.ofRows
private theorem box27758_9_gram48_run0_eq : (box27758_9_gram46_right.bind (run row27758Orientation.signs 32 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a061325065407620a165709460945274736470548593654342818271826187418541534140312160762086946594639461947094609470548493819375914391509195419031)) = box27758_9_gram48_run0 := by decide +kernel

private def box27758_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram48_run0.bind (run row27758Orientation.signs 17 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a06132506540))).map Grid.toRows)
private def box27758_9_gram48_run32 : Option (Grid 12) := box27758_9_gram48_run32Rows.map Grid.ofRows
private theorem box27758_9_gram48_run32_eq : (box27758_9_gram48_run0.bind (run row27758Orientation.signs 17 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a06132506540)) = box27758_9_gram48_run32 := by decide +kernel

private theorem box27758_9_gram48_run : box27758_9_gram46_right.bind (run row27758Orientation.signs 49 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a061325065407620a165709460945274736470548593654342818271826187418541534140312160762086946594639461947094609470548493819375914391509195419031) = box27758_9_gram48_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a061325065407620a165709460945274736470548593654342818271826187418541534140312160762086946594639461947094609470548493819375914391509195419031 box27758_9_gram48_run0_eq (box27758_9_gram48_run32_eq)

def box27758_9_gram48 : Tree 12 := .close 49 0x85a6a89686a565747632a841a950a4503250a495a16573645273a062a061325065407620a165709460945274736470548593654342818271826187418541534140312160762086946594639461947094609470548493819375914391509195419031
private theorem box27758_9_gram48_checked : box27758_9_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram48_run (by decide +kernel)

def box27758_9_gram46 : Tree 12 := .split 6 0x719497647620709497646094 1 9 (120318326228836) box27758_9_gram47 box27758_9_gram48
private theorem box27758_9_gram46_checked : box27758_9_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram46_run box27758_9_gram46_left_eq box27758_9_gram46_right_eq box27758_9_gram47_checked box27758_9_gram48_checked

def box27758_9_gram42 : Tree 12 := .split 20 0x70547591976476207054759197647620705470946094758485935341403182304391509195419031 4 6 (-83795941657017) box27758_9_gram43 box27758_9_gram46
private theorem box27758_9_gram42_checked : box27758_9_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram42_run box27758_9_gram42_left_eq box27758_9_gram42_right_eq box27758_9_gram43_checked box27758_9_gram46_checked

def box27758_9_gram38 : Tree 12 := .split 0 0x0 1 9 (110633446675613) box27758_9_gram39 box27758_9_gram42
private theorem box27758_9_gram38_checked : box27758_9_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram38_run box27758_9_gram38_left_eq box27758_9_gram38_right_eq box27758_9_gram39_checked box27758_9_gram42_checked

def box27758_9_gram32 : Tree 12 := .split 4 0x5341403181934391 4 6 (-95040150798001) box27758_9_gram33 box27758_9_gram38
private theorem box27758_9_gram32_checked : box27758_9_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram32_run box27758_9_gram32_left_eq box27758_9_gram32_right_eq box27758_9_gram33_checked box27758_9_gram38_checked

def box27758_9_gram30 : Tree 12 := .split 0 0x0 1 9 (91263687569168) box27758_9_gram31 box27758_9_gram32
theorem box27758_9_gram30_checked : box27758_9_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram30_run box27758_9_gram30_left_eq box27758_9_gram30_right_eq box27758_9_gram31_checked box27758_9_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
