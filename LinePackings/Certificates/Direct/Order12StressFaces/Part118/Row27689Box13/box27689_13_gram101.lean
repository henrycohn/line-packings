module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

/-! # Gram checks for row 27689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram81_right.bind (run row27689Orientation.signs 3 0x75a885a3a387))).map Grid.toRows)
private def box27689_13_gram101_run0 : Option (Grid 12) := box27689_13_gram101_run0Rows.map Grid.ofRows
private theorem box27689_13_gram101_run0_eq : (box27689_13_gram81_right.bind (run row27689Orientation.signs 3 0x75a885a3a387)) = box27689_13_gram101_run0 := by decide +kernel

private theorem box27689_13_gram101_run : box27689_13_gram81_right.bind (run row27689Orientation.signs 3 0x75a885a3a387) = box27689_13_gram101_run0 :=
  box27689_13_gram101_run0_eq

private def box27689_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram101_run0 0 0 1 7 (-49564264991084) false).map Grid.toRows)
private def box27689_13_gram101_left : Option (Grid 12) := box27689_13_gram101_leftRows.map Grid.ofRows
private theorem box27689_13_gram101_left_eq : splitChild? row27689Orientation.signs box27689_13_gram101_run0 0 0 1 7 (-49564264991084) false = box27689_13_gram101_left := by decide +kernel

private def box27689_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram101_run0 0 0 1 7 (-49564264991084) true).map Grid.toRows)
private def box27689_13_gram101_right : Option (Grid 12) := box27689_13_gram101_rightRows.map Grid.ofRows
private theorem box27689_13_gram101_right_eq : splitChild? row27689Orientation.signs box27689_13_gram101_run0 0 0 1 7 (-49564264991084) true = box27689_13_gram101_right := by decide +kernel

private def box27689_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram101_left.bind (run row27689Orientation.signs 8 0x75a3537175a350435471437182713271))).map Grid.toRows)
private def box27689_13_gram102_run0 : Option (Grid 12) := box27689_13_gram102_run0Rows.map Grid.ofRows
private theorem box27689_13_gram102_run0_eq : (box27689_13_gram101_left.bind (run row27689Orientation.signs 8 0x75a3537175a350435471437182713271)) = box27689_13_gram102_run0 := by decide +kernel

private theorem box27689_13_gram102_run : box27689_13_gram101_left.bind (run row27689Orientation.signs 8 0x75a3537175a350435471437182713271) = box27689_13_gram102_run0 :=
  box27689_13_gram102_run0_eq

private def box27689_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram102_run0 0 0 3 7 (109242110007976) false).map Grid.toRows)
private def box27689_13_gram102_left : Option (Grid 12) := box27689_13_gram102_leftRows.map Grid.ofRows
private theorem box27689_13_gram102_left_eq : splitChild? row27689Orientation.signs box27689_13_gram102_run0 0 0 3 7 (109242110007976) false = box27689_13_gram102_left := by decide +kernel

private def box27689_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram102_run0 0 0 3 7 (109242110007976) true).map Grid.toRows)
private def box27689_13_gram102_right : Option (Grid 12) := box27689_13_gram102_rightRows.map Grid.ofRows
private theorem box27689_13_gram102_right_eq : splitChild? row27689Orientation.signs box27689_13_gram102_run0 0 0 3 7 (109242110007976) true = box27689_13_gram102_right := by decide +kernel

private def box27689_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram102_left.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b57343517051762121803270b375617575a382738073547153717051327061a575a3a1535371705175a3537175a3a0735371a0515431503143a7a387a18775a39173817353717031))).map Grid.toRows)
private def box27689_13_gram103_run0 : Option (Grid 12) := box27689_13_gram103_run0Rows.map Grid.ofRows
private theorem box27689_13_gram103_run0_eq : (box27689_13_gram102_left.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b57343517051762121803270b375617575a382738073547153717051327061a575a3a1535371705175a3537175a3a0735371a0515431503143a7a387a18775a39173817353717031)) = box27689_13_gram103_run0 := by decide +kernel

private def box27689_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram103_run0.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b573435170517621))).map Grid.toRows)
private def box27689_13_gram103_run32 : Option (Grid 12) := box27689_13_gram103_run32Rows.map Grid.ofRows
private theorem box27689_13_gram103_run32_eq : (box27689_13_gram103_run0.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b573435170517621)) = box27689_13_gram103_run32 := by decide +kernel

private def box27689_13_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram103_run32.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3))).map Grid.toRows)
private def box27689_13_gram103_run64 : Option (Grid 12) := box27689_13_gram103_run64Rows.map Grid.ofRows
private theorem box27689_13_gram103_run64_eq : (box27689_13_gram103_run32.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3)) = box27689_13_gram103_run64 := by decide +kernel

private def box27689_13_gram103_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram103_run64.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a8))).map Grid.toRows)
private def box27689_13_gram103_run96 : Option (Grid 12) := box27689_13_gram103_run96Rows.map Grid.ofRows
private theorem box27689_13_gram103_run96_eq : (box27689_13_gram103_run64.bind (run row27689Orientation.signs 32 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a8)) = box27689_13_gram103_run96 := by decide +kernel

private def box27689_13_gram103_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram103_run96.bind (run row27689Orientation.signs 8 0x80628042604286b182b142b1b2614031))).map Grid.toRows)
private def box27689_13_gram103_run128 : Option (Grid 12) := box27689_13_gram103_run128Rows.map Grid.ofRows
private theorem box27689_13_gram103_run128_eq : (box27689_13_gram103_run96.bind (run row27689Orientation.signs 8 0x80628042604286b182b142b1b2614031)) = box27689_13_gram103_run128 := by decide +kernel

private theorem box27689_13_gram103_run : box27689_13_gram102_left.bind (run row27689Orientation.signs 136 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b57343517051762121803270b375617575a382738073547153717051327061a575a3a1535371705175a3537175a3a0735371a0515431503143a7a387a18775a39173817353717031) = box27689_13_gram103_run128 :=
  run_from_eq row27689Orientation.signs 32 104 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b57343517051762121803270b375617575a382738073547153717051327061a575a3a1535371705175a3537175a3a0735371a0515431503143a7a387a18775a39173817353717031 box27689_13_gram103_run0_eq (run_from_eq row27689Orientation.signs 32 72 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b573435170517621 box27689_13_gram103_run32_eq (run_from_eq row27689Orientation.signs 32 40 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3 box27689_13_gram103_run64_eq (run_from_eq row27689Orientation.signs 32 8 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a8 box27689_13_gram103_run96_eq (box27689_13_gram103_run128_eq))))

def box27689_13_gram103 : Tree 12 := .close 136 0x80628042604286b182b142b1b2614031213043b961b864b742b760b7328781b6b176b7857685b48564858675b375617585b4b584b084b1748273b072607286b1b26182614351762132a0b4902180b7a884a7b576ba857685b175617575a3ba93b193b0838573a27382738073a053b07286b1857154715371b2617051403186217621b7a8b576ba85b375b175617575a3ba93b193b573857353714351762132a02180a940b576b375617575a3a27382738073a953a453a0538571547153714031762195b7b5766175b57343517051762121803270b375617575a382738073547153717051327061a575a3a1535371705175a3537175a3a0735371a0515431503143a7a387a18775a39173817353717031
private theorem box27689_13_gram103_checked : box27689_13_gram103.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram103_run (by decide +kernel)

private def box27689_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram102_right.bind (run row27689Orientation.signs 2 0xa3757531))).map Grid.toRows)
private def box27689_13_gram104_run0 : Option (Grid 12) := box27689_13_gram104_run0Rows.map Grid.ofRows
private theorem box27689_13_gram104_run0_eq : (box27689_13_gram102_right.bind (run row27689Orientation.signs 2 0xa3757531)) = box27689_13_gram104_run0 := by decide +kernel

private theorem box27689_13_gram104_run : box27689_13_gram102_right.bind (run row27689Orientation.signs 2 0xa3757531) = box27689_13_gram104_run0 :=
  box27689_13_gram104_run0_eq

def box27689_13_gram104 : Tree 12 := .close 2 0xa3757531
private theorem box27689_13_gram104_checked : box27689_13_gram104.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram104_run (by decide +kernel)

def box27689_13_gram102 : Tree 12 := .split 8 0x75a3537175a350435471437182713271 3 7 (109242110007976) box27689_13_gram103 box27689_13_gram104
private theorem box27689_13_gram102_checked : box27689_13_gram102.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram102_run box27689_13_gram102_left_eq box27689_13_gram102_right_eq box27689_13_gram103_checked box27689_13_gram104_checked

private def box27689_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram101_right.bind (run row27689Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27689_13_gram105_run0 : Option (Grid 12) := box27689_13_gram105_run0Rows.map Grid.ofRows
private theorem box27689_13_gram105_run0_eq : (box27689_13_gram101_right.bind (run row27689Orientation.signs 2 0x32707031)) = box27689_13_gram105_run0 := by decide +kernel

private theorem box27689_13_gram105_run : box27689_13_gram101_right.bind (run row27689Orientation.signs 2 0x32707031) = box27689_13_gram105_run0 :=
  box27689_13_gram105_run0_eq

private def box27689_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram105_run0 0 0 3 7 (109242110007976) false).map Grid.toRows)
private def box27689_13_gram105_left : Option (Grid 12) := box27689_13_gram105_leftRows.map Grid.ofRows
private theorem box27689_13_gram105_left_eq : splitChild? row27689Orientation.signs box27689_13_gram105_run0 0 0 3 7 (109242110007976) false = box27689_13_gram105_left := by decide +kernel

private def box27689_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram105_run0 0 0 3 7 (109242110007976) true).map Grid.toRows)
private def box27689_13_gram105_right : Option (Grid 12) := box27689_13_gram105_rightRows.map Grid.ofRows
private theorem box27689_13_gram105_right_eq : splitChild? row27689Orientation.signs box27689_13_gram105_run0 0 0 3 7 (109242110007976) true = box27689_13_gram105_right := by decide +kernel

private def box27689_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram105_left.bind (run row27689Orientation.signs 10 0x75a3b573537175a353713270a387b37575a37031))).map Grid.toRows)
private def box27689_13_gram106_run0 : Option (Grid 12) := box27689_13_gram106_run0Rows.map Grid.ofRows
private theorem box27689_13_gram106_run0_eq : (box27689_13_gram105_left.bind (run row27689Orientation.signs 10 0x75a3b573537175a353713270a387b37575a37031)) = box27689_13_gram106_run0 := by decide +kernel

private theorem box27689_13_gram106_run : box27689_13_gram105_left.bind (run row27689Orientation.signs 10 0x75a3b573537175a353713270a387b37575a37031) = box27689_13_gram106_run0 :=
  box27689_13_gram106_run0_eq

private def box27689_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram106_run0 0 0 1 7 (-38623278546706) false).map Grid.toRows)
private def box27689_13_gram106_left : Option (Grid 12) := box27689_13_gram106_leftRows.map Grid.ofRows
private theorem box27689_13_gram106_left_eq : splitChild? row27689Orientation.signs box27689_13_gram106_run0 0 0 1 7 (-38623278546706) false = box27689_13_gram106_left := by decide +kernel

private def box27689_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram106_run0 0 0 1 7 (-38623278546706) true).map Grid.toRows)
private def box27689_13_gram106_right : Option (Grid 12) := box27689_13_gram106_rightRows.map Grid.ofRows
private theorem box27689_13_gram106_right_eq : splitChild? row27689Orientation.signs box27689_13_gram106_run0 0 0 1 7 (-38623278546706) true = box27689_13_gram106_right := by decide +kernel

private def box27689_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram106_left.bind (run row27689Orientation.signs 32 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b176617575a3b17380735371705176212180b375617575a3b193b57380735371827170517621218061a5b37575a38273a173817380735073914353714371827132717031))).map Grid.toRows)
private def box27689_13_gram107_run0 : Option (Grid 12) := box27689_13_gram107_run0Rows.map Grid.ofRows
private theorem box27689_13_gram107_run0_eq : (box27689_13_gram106_left.bind (run row27689Orientation.signs 32 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b176617575a3b17380735371705176212180b375617575a3b193b57380735371827170517621218061a5b37575a38273a173817380735073914353714371827132717031)) = box27689_13_gram107_run0 := by decide +kernel

private def box27689_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram107_run0.bind (run row27689Orientation.signs 23 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b1766175))).map Grid.toRows)
private def box27689_13_gram107_run32 : Option (Grid 12) := box27689_13_gram107_run32Rows.map Grid.ofRows
private theorem box27689_13_gram107_run32_eq : (box27689_13_gram107_run0.bind (run row27689Orientation.signs 23 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b1766175)) = box27689_13_gram107_run32 := by decide +kernel

private theorem box27689_13_gram107_run : box27689_13_gram106_left.bind (run row27689Orientation.signs 55 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b176617575a3b17380735371705176212180b375617575a3b193b57380735371827170517621218061a5b37575a38273a173817380735073914353714371827132717031) = box27689_13_gram107_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b176617575a3b17380735371705176212180b375617575a3b193b57380735371827170517621218061a5b37575a38273a173817380735073914353714371827132717031 box27689_13_gram107_run0_eq (box27689_13_gram107_run32_eq)

def box27689_13_gram107 : Tree 12 := .close 55 0x706363726072706276b1b78132617051603163b8b1766175b193607286b1b7818671b371762121803270b176617575a3b17380735371705176212180b375617575a3b193b57380735371827170517621218061a5b37575a38273a173817380735073914353714371827132717031
private theorem box27689_13_gram107_checked : box27689_13_gram107.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram107_run (by decide +kernel)

private def box27689_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram106_right.bind (run row27689Orientation.signs 3 0x803181748073))).map Grid.toRows)
private def box27689_13_gram108_run0 : Option (Grid 12) := box27689_13_gram108_run0Rows.map Grid.ofRows
private theorem box27689_13_gram108_run0_eq : (box27689_13_gram106_right.bind (run row27689Orientation.signs 3 0x803181748073)) = box27689_13_gram108_run0 := by decide +kernel

private theorem box27689_13_gram108_run : box27689_13_gram106_right.bind (run row27689Orientation.signs 3 0x803181748073) = box27689_13_gram108_run0 :=
  box27689_13_gram108_run0_eq

def box27689_13_gram108 : Tree 12 := .close 3 0x803181748073
private theorem box27689_13_gram108_checked : box27689_13_gram108.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram108_run (by decide +kernel)

def box27689_13_gram106 : Tree 12 := .split 10 0x75a3b573537175a353713270a387b37575a37031 1 7 (-38623278546706) box27689_13_gram107 box27689_13_gram108
private theorem box27689_13_gram106_checked : box27689_13_gram106.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram106_run box27689_13_gram106_left_eq box27689_13_gram106_right_eq box27689_13_gram107_checked box27689_13_gram108_checked

private def box27689_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram105_right.bind (run row27689Orientation.signs 21 0x80737051503175a3537175a3537161a575a35371b397a387a18775a38273817350436372437132717031))).map Grid.toRows)
private def box27689_13_gram109_run0 : Option (Grid 12) := box27689_13_gram109_run0Rows.map Grid.ofRows
private theorem box27689_13_gram109_run0_eq : (box27689_13_gram105_right.bind (run row27689Orientation.signs 21 0x80737051503175a3537175a3537161a575a35371b397a387a18775a38273817350436372437132717031)) = box27689_13_gram109_run0 := by decide +kernel

private theorem box27689_13_gram109_run : box27689_13_gram105_right.bind (run row27689Orientation.signs 21 0x80737051503175a3537175a3537161a575a35371b397a387a18775a38273817350436372437132717031) = box27689_13_gram109_run0 :=
  box27689_13_gram109_run0_eq

private def box27689_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram109_run0 0 0 1 7 (-38623278546706) false).map Grid.toRows)
private def box27689_13_gram109_left : Option (Grid 12) := box27689_13_gram109_leftRows.map Grid.ofRows
private theorem box27689_13_gram109_left_eq : splitChild? row27689Orientation.signs box27689_13_gram109_run0 0 0 1 7 (-38623278546706) false = box27689_13_gram109_left := by decide +kernel

private def box27689_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram109_run0 0 0 1 7 (-38623278546706) true).map Grid.toRows)
private def box27689_13_gram109_right : Option (Grid 12) := box27689_13_gram109_rightRows.map Grid.ofRows
private theorem box27689_13_gram109_right_eq : splitChild? row27689Orientation.signs box27689_13_gram109_run0 0 0 1 7 (-38623278546706) true = box27689_13_gram109_right := by decide +kernel

private def box27689_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram109_left.bind (run row27689Orientation.signs 32 0xb18781b6b1766175b76575a3b593b193867153717621218095b7b576b3766375617575a380739753537182717051954176212180617575a354a38073a45391435471537143718271705170312180))).map Grid.toRows)
private def box27689_13_gram110_run0 : Option (Grid 12) := box27689_13_gram110_run0Rows.map Grid.ofRows
private theorem box27689_13_gram110_run0_eq : (box27689_13_gram109_left.bind (run row27689Orientation.signs 32 0xb18781b6b1766175b76575a3b593b193867153717621218095b7b576b3766375617575a380739753537182717051954176212180617575a354a38073a45391435471537143718271705170312180)) = box27689_13_gram110_run0 := by decide +kernel

private def box27689_13_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram110_run0.bind (run row27689Orientation.signs 7 0xb18781b6b1766175b76575a3b593))).map Grid.toRows)
private def box27689_13_gram110_run32 : Option (Grid 12) := box27689_13_gram110_run32Rows.map Grid.ofRows
private theorem box27689_13_gram110_run32_eq : (box27689_13_gram110_run0.bind (run row27689Orientation.signs 7 0xb18781b6b1766175b76575a3b593)) = box27689_13_gram110_run32 := by decide +kernel

private theorem box27689_13_gram110_run : box27689_13_gram109_left.bind (run row27689Orientation.signs 39 0xb18781b6b1766175b76575a3b593b193867153717621218095b7b576b3766375617575a380739753537182717051954176212180617575a354a38073a45391435471537143718271705170312180) = box27689_13_gram110_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0xb18781b6b1766175b76575a3b593b193867153717621218095b7b576b3766375617575a380739753537182717051954176212180617575a354a38073a45391435471537143718271705170312180 box27689_13_gram110_run0_eq (box27689_13_gram110_run32_eq)

def box27689_13_gram110 : Tree 12 := .close 39 0xb18781b6b1766175b76575a3b593b193867153717621218095b7b576b3766375617575a380739753537182717051954176212180617575a354a38073a45391435471537143718271705170312180
private theorem box27689_13_gram110_checked : box27689_13_gram110.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram110_run (by decide +kernel)

private def box27689_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram109_right.bind (run row27689Orientation.signs 2 0x80318174))).map Grid.toRows)
private def box27689_13_gram111_run0 : Option (Grid 12) := box27689_13_gram111_run0Rows.map Grid.ofRows
private theorem box27689_13_gram111_run0_eq : (box27689_13_gram109_right.bind (run row27689Orientation.signs 2 0x80318174)) = box27689_13_gram111_run0 := by decide +kernel

private theorem box27689_13_gram111_run : box27689_13_gram109_right.bind (run row27689Orientation.signs 2 0x80318174) = box27689_13_gram111_run0 :=
  box27689_13_gram111_run0_eq

def box27689_13_gram111 : Tree 12 := .close 2 0x80318174
private theorem box27689_13_gram111_checked : box27689_13_gram111.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram111_run (by decide +kernel)

def box27689_13_gram109 : Tree 12 := .split 21 0x80737051503175a3537175a3537161a575a35371b397a387a18775a38273817350436372437132717031 1 7 (-38623278546706) box27689_13_gram110 box27689_13_gram111
private theorem box27689_13_gram109_checked : box27689_13_gram109.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram109_run box27689_13_gram109_left_eq box27689_13_gram109_right_eq box27689_13_gram110_checked box27689_13_gram111_checked

def box27689_13_gram105 : Tree 12 := .split 2 0x32707031 3 7 (109242110007976) box27689_13_gram106 box27689_13_gram109
private theorem box27689_13_gram105_checked : box27689_13_gram105.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram105_run box27689_13_gram105_left_eq box27689_13_gram105_right_eq box27689_13_gram106_checked box27689_13_gram109_checked

def box27689_13_gram101 : Tree 12 := .split 3 0x75a885a3a387 1 7 (-49564264991084) box27689_13_gram102 box27689_13_gram105
theorem box27689_13_gram101_checked : box27689_13_gram101.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram101_run box27689_13_gram101_left_eq box27689_13_gram101_right_eq box27689_13_gram102_checked box27689_13_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
