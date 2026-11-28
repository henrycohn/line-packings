module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram75_right.bind (run row27689Orientation.signs 3 0x75a885a3a387))).map Grid.toRows)
private def box27689_12_gram93_run0 : Option (Grid 12) := box27689_12_gram93_run0Rows.map Grid.ofRows
private theorem box27689_12_gram93_run0_eq : (box27689_12_gram75_right.bind (run row27689Orientation.signs 3 0x75a885a3a387)) = box27689_12_gram93_run0 := by decide +kernel

private theorem box27689_12_gram93_run : box27689_12_gram75_right.bind (run row27689Orientation.signs 3 0x75a885a3a387) = box27689_12_gram93_run0 :=
  box27689_12_gram93_run0_eq

private def box27689_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram93_run0 0 0 1 7 (-48724680901513) false).map Grid.toRows)
private def box27689_12_gram93_left : Option (Grid 12) := box27689_12_gram93_leftRows.map Grid.ofRows
private theorem box27689_12_gram93_left_eq : splitChild? row27689Orientation.signs box27689_12_gram93_run0 0 0 1 7 (-48724680901513) false = box27689_12_gram93_left := by decide +kernel

private def box27689_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram93_run0 0 0 1 7 (-48724680901513) true).map Grid.toRows)
private def box27689_12_gram93_right : Option (Grid 12) := box27689_12_gram93_rightRows.map Grid.ofRows
private theorem box27689_12_gram93_right_eq : splitChild? row27689Orientation.signs box27689_12_gram93_run0 0 0 1 7 (-48724680901513) true = box27689_12_gram93_right := by decide +kernel

private def box27689_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram93_left.bind (run row27689Orientation.signs 10 0x9541321075a39143504354716371437182713271))).map Grid.toRows)
private def box27689_12_gram94_run0 : Option (Grid 12) := box27689_12_gram94_run0Rows.map Grid.ofRows
private theorem box27689_12_gram94_run0_eq : (box27689_12_gram93_left.bind (run row27689Orientation.signs 10 0x9541321075a39143504354716371437182713271)) = box27689_12_gram94_run0 := by decide +kernel

private theorem box27689_12_gram94_run : box27689_12_gram93_left.bind (run row27689Orientation.signs 10 0x9541321075a39143504354716371437182713271) = box27689_12_gram94_run0 :=
  box27689_12_gram94_run0_eq

private def box27689_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram94_run0 0 0 3 7 (108500462940774) false).map Grid.toRows)
private def box27689_12_gram94_left : Option (Grid 12) := box27689_12_gram94_leftRows.map Grid.ofRows
private theorem box27689_12_gram94_left_eq : splitChild? row27689Orientation.signs box27689_12_gram94_run0 0 0 3 7 (108500462940774) false = box27689_12_gram94_left := by decide +kernel

private def box27689_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram94_run0 0 0 3 7 (108500462940774) true).map Grid.toRows)
private def box27689_12_gram94_right : Option (Grid 12) := box27689_12_gram94_rightRows.map Grid.ofRows
private theorem box27689_12_gram94_right_eq : splitChild? row27689Orientation.signs box27689_12_gram94_run0 0 0 3 7 (108500462940774) true = box27689_12_gram94_right := by decide +kernel

private def box27689_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram94_left.bind (run row27689Orientation.signs 32 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051762121803270617575a382738073547153717051327084a761a5b37575a3a453a153547153717051503175a35371543143a7a387a18775a38173637253717031))).map Grid.toRows)
private def box27689_12_gram95_run0 : Option (Grid 12) := box27689_12_gram95_run0Rows.map Grid.ofRows
private theorem box27689_12_gram95_run0_eq : (box27689_12_gram94_left.bind (run row27689Orientation.signs 32 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051762121803270617575a382738073547153717051327084a761a5b37575a3a453a153547153717051503175a35371543143a7a387a18775a38173637253717031)) = box27689_12_gram95_run0 := by decide +kernel

private def box27689_12_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram95_run0.bind (run row27689Orientation.signs 32 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051))).map Grid.toRows)
private def box27689_12_gram95_run32 : Option (Grid 12) := box27689_12_gram95_run32Rows.map Grid.ofRows
private theorem box27689_12_gram95_run32_eq : (box27689_12_gram95_run0.bind (run row27689Orientation.signs 32 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051)) = box27689_12_gram95_run32 := by decide +kernel

private def box27689_12_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram95_run32.bind (run row27689Orientation.signs 32 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576))).map Grid.toRows)
private def box27689_12_gram95_run64 : Option (Grid 12) := box27689_12_gram95_run64Rows.map Grid.ofRows
private theorem box27689_12_gram95_run64_eq : (box27689_12_gram95_run32.bind (run row27689Orientation.signs 32 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576)) = box27689_12_gram95_run64 := by decide +kernel

private def box27689_12_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram95_run64.bind (run row27689Orientation.signs 23 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b2818571))).map Grid.toRows)
private def box27689_12_gram95_run96 : Option (Grid 12) := box27689_12_gram95_run96Rows.map Grid.ofRows
private theorem box27689_12_gram95_run96_eq : (box27689_12_gram95_run64.bind (run row27689Orientation.signs 23 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b2818571)) = box27689_12_gram95_run96 := by decide +kernel

private theorem box27689_12_gram95_run : box27689_12_gram94_left.bind (run row27689Orientation.signs 119 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051762121803270617575a382738073547153717051327084a761a5b37575a3a453a153547153717051503175a35371543143a7a387a18775a38173637253717031) = box27689_12_gram95_run96 :=
  run_from_eq row27689Orientation.signs 32 87 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051762121803270617575a382738073547153717051327084a761a5b37575a3a453a153547153717051503175a35371543143a7a387a18775a38173637253717031 box27689_12_gram95_run0_eq (run_from_eq row27689Orientation.signs 32 55 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051 box27689_12_gram95_run32_eq (run_from_eq row27689Orientation.signs 32 23 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576 box27689_12_gram95_run64_eq (box27689_12_gram95_run96_eq)))

def box27689_12_gram95 : Tree 12 := .close 119 0x90849083807370b2b281b261826198b021b0b7a8b186ba856175b584b084ba93b19376838573b07286b1b28185715471b2617051403186217621b49063b8b7a8b576ba85b485b3756375b175617575a3ba93b193b083b5738573b07286b185715371b261435176212180a940b576b176b375617575a3b193b57382738073a95354715371a0517051503140318621762121803270b576b3766375617575a382738073a453a1535471537143517051762121803270617575a382738073547153717051327084a761a5b37575a3a453a153547153717051503175a35371543143a7a387a18775a38173637253717031
private theorem box27689_12_gram95_checked : box27689_12_gram95.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram95_run (by decide +kernel)

private def box27689_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram94_right.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_12_gram96_run0 : Option (Grid 12) := box27689_12_gram96_run0Rows.map Grid.ofRows
private theorem box27689_12_gram96_run0_eq : (box27689_12_gram94_right.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_12_gram96_run0 := by decide +kernel

private theorem box27689_12_gram96_run : box27689_12_gram94_right.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_12_gram96_run0 :=
  box27689_12_gram96_run0_eq

def box27689_12_gram96 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_12_gram96_checked : box27689_12_gram96.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram96_run (by decide +kernel)

def box27689_12_gram94 : Tree 12 := .split 10 0x9541321075a39143504354716371437182713271 3 7 (108500462940774) box27689_12_gram95 box27689_12_gram96
private theorem box27689_12_gram94_checked : box27689_12_gram94.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram94_run box27689_12_gram94_left_eq box27689_12_gram94_right_eq box27689_12_gram95_checked box27689_12_gram96_checked

private def box27689_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram93_right.bind (run row27689Orientation.signs 4 0x5471327075a37031))).map Grid.toRows)
private def box27689_12_gram97_run0 : Option (Grid 12) := box27689_12_gram97_run0Rows.map Grid.ofRows
private theorem box27689_12_gram97_run0_eq : (box27689_12_gram93_right.bind (run row27689Orientation.signs 4 0x5471327075a37031)) = box27689_12_gram97_run0 := by decide +kernel

private theorem box27689_12_gram97_run : box27689_12_gram93_right.bind (run row27689Orientation.signs 4 0x5471327075a37031) = box27689_12_gram97_run0 :=
  box27689_12_gram97_run0_eq

private def box27689_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram97_run0 0 0 3 7 (108500462940774) false).map Grid.toRows)
private def box27689_12_gram97_left : Option (Grid 12) := box27689_12_gram97_leftRows.map Grid.ofRows
private theorem box27689_12_gram97_left_eq : splitChild? row27689Orientation.signs box27689_12_gram97_run0 0 0 3 7 (108500462940774) false = box27689_12_gram97_left := by decide +kernel

private def box27689_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram97_run0 0 0 3 7 (108500462940774) true).map Grid.toRows)
private def box27689_12_gram97_right : Option (Grid 12) := box27689_12_gram97_rightRows.map Grid.ofRows
private theorem box27689_12_gram97_right_eq : splitChild? row27689Orientation.signs box27689_12_gram97_run0 0 0 3 7 (108500462940774) true = box27689_12_gram97_right := by decide +kernel

private def box27689_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram97_left.bind (run row27689Orientation.signs 18 0x43a78273b173a471a051b193914343a761a5b37575a3b5733270a387a187817353717031))).map Grid.toRows)
private def box27689_12_gram98_run0 : Option (Grid 12) := box27689_12_gram98_run0Rows.map Grid.ofRows
private theorem box27689_12_gram98_run0_eq : (box27689_12_gram97_left.bind (run row27689Orientation.signs 18 0x43a78273b173a471a051b193914343a761a5b37575a3b5733270a387a187817353717031)) = box27689_12_gram98_run0 := by decide +kernel

private theorem box27689_12_gram98_run : box27689_12_gram97_left.bind (run row27689Orientation.signs 18 0x43a78273b173a471a051b193914343a761a5b37575a3b5733270a387a187817353717031) = box27689_12_gram98_run0 :=
  box27689_12_gram98_run0_eq

private def box27689_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram98_run0 0 0 1 7 (-37656421192986) false).map Grid.toRows)
private def box27689_12_gram98_left : Option (Grid 12) := box27689_12_gram98_leftRows.map Grid.ofRows
private theorem box27689_12_gram98_left_eq : splitChild? row27689Orientation.signs box27689_12_gram98_run0 0 0 1 7 (-37656421192986) false = box27689_12_gram98_left := by decide +kernel

private def box27689_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram98_run0 0 0 1 7 (-37656421192986) true).map Grid.toRows)
private def box27689_12_gram98_right : Option (Grid 12) := box27689_12_gram98_rightRows.map Grid.ofRows
private theorem box27689_12_gram98_right_eq : splitChild? row27689Orientation.signs box27689_12_gram98_run0 0 0 1 7 (-37656421192986) true = box27689_12_gram98_right := by decide +kernel

private def box27689_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram98_left.bind (run row27689Orientation.signs 32 0x85b995b7b57697a395a375a38573b78153717621a9409840b1766175a051954140317621218085a7a187a175617575a38173a073807350735371437182717031))).map Grid.toRows)
private def box27689_12_gram99_run0 : Option (Grid 12) := box27689_12_gram99_run0Rows.map Grid.ofRows
private theorem box27689_12_gram99_run0_eq : (box27689_12_gram98_left.bind (run row27689Orientation.signs 32 0x85b995b7b57697a395a375a38573b78153717621a9409840b1766175a051954140317621218085a7a187a175617575a38173a073807350735371437182717031)) = box27689_12_gram99_run0 := by decide +kernel

private theorem box27689_12_gram99_run : box27689_12_gram98_left.bind (run row27689Orientation.signs 32 0x85b995b7b57697a395a375a38573b78153717621a9409840b1766175a051954140317621218085a7a187a175617575a38173a073807350735371437182717031) = box27689_12_gram99_run0 :=
  box27689_12_gram99_run0_eq

def box27689_12_gram99 : Tree 12 := .close 32 0x85b995b7b57697a395a375a38573b78153717621a9409840b1766175a051954140317621218085a7a187a175617575a38173a073807350735371437182717031
private theorem box27689_12_gram99_checked : box27689_12_gram99.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram99_run (by decide +kernel)

private def box27689_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram98_right.bind (run row27689Orientation.signs 3 0x803181748073))).map Grid.toRows)
private def box27689_12_gram100_run0 : Option (Grid 12) := box27689_12_gram100_run0Rows.map Grid.ofRows
private theorem box27689_12_gram100_run0_eq : (box27689_12_gram98_right.bind (run row27689Orientation.signs 3 0x803181748073)) = box27689_12_gram100_run0 := by decide +kernel

private theorem box27689_12_gram100_run : box27689_12_gram98_right.bind (run row27689Orientation.signs 3 0x803181748073) = box27689_12_gram100_run0 :=
  box27689_12_gram100_run0_eq

def box27689_12_gram100 : Tree 12 := .close 3 0x803181748073
private theorem box27689_12_gram100_checked : box27689_12_gram100.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram100_run (by decide +kernel)

def box27689_12_gram98 : Tree 12 := .split 18 0x43a78273b173a471a051b193914343a761a5b37575a3b5733270a387a187817353717031 1 7 (-37656421192986) box27689_12_gram99 box27689_12_gram100
private theorem box27689_12_gram98_checked : box27689_12_gram98.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram98_run box27689_12_gram98_left_eq box27689_12_gram98_right_eq box27689_12_gram99_checked box27689_12_gram100_checked

private def box27689_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram97_right.bind (run row27689Orientation.signs 32 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a375a3537182712180a94075a38073a4715371a0517051a17575a39143a0434351a05140515341503161a554a3a471a387a1879873827381735073537143717031))).map Grid.toRows)
private def box27689_12_gram101_run0 : Option (Grid 12) := box27689_12_gram101_run0Rows.map Grid.ofRows
private theorem box27689_12_gram101_run0_eq : (box27689_12_gram97_right.bind (run row27689Orientation.signs 32 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a375a3537182712180a94075a38073a4715371a0517051a17575a39143a0434351a05140515341503161a554a3a471a387a1879873827381735073537143717031)) = box27689_12_gram101_run0 := by decide +kernel

private def box27689_12_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram101_run0.bind (run row27689Orientation.signs 19 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a3))).map Grid.toRows)
private def box27689_12_gram101_run32 : Option (Grid 12) := box27689_12_gram101_run32Rows.map Grid.ofRows
private theorem box27689_12_gram101_run32_eq : (box27689_12_gram101_run0.bind (run row27689Orientation.signs 19 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a3)) = box27689_12_gram101_run32 := by decide +kernel

private theorem box27689_12_gram101_run : box27689_12_gram97_right.bind (run row27689Orientation.signs 51 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a375a3537182712180a94075a38073a4715371a0517051a17575a39143a0434351a05140515341503161a554a3a471a387a1879873827381735073537143717031) = box27689_12_gram101_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a375a3537182712180a94075a38073a4715371a0517051a17575a39143a0434351a05140515341503161a554a3a471a387a1879873827381735073537143717031 box27689_12_gram101_run0_eq (box27689_12_gram101_run32_eq)

private def box27689_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram101_run32 0 0 1 7 (-37656421192986) false).map Grid.toRows)
private def box27689_12_gram101_left : Option (Grid 12) := box27689_12_gram101_leftRows.map Grid.ofRows
private theorem box27689_12_gram101_left_eq : splitChild? row27689Orientation.signs box27689_12_gram101_run32 0 0 1 7 (-37656421192986) false = box27689_12_gram101_left := by decide +kernel

private def box27689_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram101_run32 0 0 1 7 (-37656421192986) true).map Grid.toRows)
private def box27689_12_gram101_right : Option (Grid 12) := box27689_12_gram101_rightRows.map Grid.ofRows
private theorem box27689_12_gram101_right_eq : splitChild? row27689Orientation.signs box27689_12_gram101_run32 0 0 1 7 (-37656421192986) true = box27689_12_gram101_right := by decide +kernel

private def box27689_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram101_left.bind (run row27689Orientation.signs 32 0x857387537581537185b995b785a7b57695a375a3b57385739753984384715371435176212180a9409840617575a354a381738073a453a043547153714371827170517031))).map Grid.toRows)
private def box27689_12_gram102_run0 : Option (Grid 12) := box27689_12_gram102_run0Rows.map Grid.ofRows
private theorem box27689_12_gram102_run0_eq : (box27689_12_gram101_left.bind (run row27689Orientation.signs 32 0x857387537581537185b995b785a7b57695a375a3b57385739753984384715371435176212180a9409840617575a354a381738073a453a043547153714371827170517031)) = box27689_12_gram102_run0 := by decide +kernel

private def box27689_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram102_run0.bind (run row27689Orientation.signs 2 0x85738753))).map Grid.toRows)
private def box27689_12_gram102_run32 : Option (Grid 12) := box27689_12_gram102_run32Rows.map Grid.ofRows
private theorem box27689_12_gram102_run32_eq : (box27689_12_gram102_run0.bind (run row27689Orientation.signs 2 0x85738753)) = box27689_12_gram102_run32 := by decide +kernel

private theorem box27689_12_gram102_run : box27689_12_gram101_left.bind (run row27689Orientation.signs 34 0x857387537581537185b995b785a7b57695a375a3b57385739753984384715371435176212180a9409840617575a354a381738073a453a043547153714371827170517031) = box27689_12_gram102_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x857387537581537185b995b785a7b57695a375a3b57385739753984384715371435176212180a9409840617575a354a381738073a453a043547153714371827170517031 box27689_12_gram102_run0_eq (box27689_12_gram102_run32_eq)

def box27689_12_gram102 : Tree 12 := .close 34 0x857387537581537185b995b785a7b57695a375a3b57385739753984384715371435176212180a9409840617575a354a381738073a453a043547153714371827170517031
private theorem box27689_12_gram102_checked : box27689_12_gram102.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram102_run (by decide +kernel)

private def box27689_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram101_right.bind (run row27689Orientation.signs 2 0x80318174))).map Grid.toRows)
private def box27689_12_gram103_run0 : Option (Grid 12) := box27689_12_gram103_run0Rows.map Grid.ofRows
private theorem box27689_12_gram103_run0_eq : (box27689_12_gram101_right.bind (run row27689Orientation.signs 2 0x80318174)) = box27689_12_gram103_run0 := by decide +kernel

private theorem box27689_12_gram103_run : box27689_12_gram101_right.bind (run row27689Orientation.signs 2 0x80318174) = box27689_12_gram103_run0 :=
  box27689_12_gram103_run0_eq

def box27689_12_gram103 : Tree 12 := .close 2 0x80318174
private theorem box27689_12_gram103_checked : box27689_12_gram103.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram103_run (by decide +kernel)

def box27689_12_gram101 : Tree 12 := .split 51 0x95a340515031a94075a39571537140515031218075a3807353718271a05170512180a17597a375a3537182712180a94075a38073a4715371a0517051a17575a39143a0434351a05140515341503161a554a3a471a387a1879873827381735073537143717031 1 7 (-37656421192986) box27689_12_gram102 box27689_12_gram103
private theorem box27689_12_gram101_checked : box27689_12_gram101.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram101_run box27689_12_gram101_left_eq box27689_12_gram101_right_eq box27689_12_gram102_checked box27689_12_gram103_checked

def box27689_12_gram97 : Tree 12 := .split 4 0x5471327075a37031 3 7 (108500462940774) box27689_12_gram98 box27689_12_gram101
private theorem box27689_12_gram97_checked : box27689_12_gram97.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram97_run box27689_12_gram97_left_eq box27689_12_gram97_right_eq box27689_12_gram98_checked box27689_12_gram101_checked

def box27689_12_gram93 : Tree 12 := .split 3 0x75a885a3a387 1 7 (-48724680901513) box27689_12_gram94 box27689_12_gram97
theorem box27689_12_gram93_checked : box27689_12_gram93.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram93_run box27689_12_gram93_left_eq box27689_12_gram93_right_eq box27689_12_gram94_checked box27689_12_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
