module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram195_right.bind (run row27658Orientation.signs 7 0xb740b083b3844371807132707310))).map Grid.toRows)
private def box27658_14_gram221_run0 : Option (Grid 12) := box27658_14_gram221_run0Rows.map Grid.ofRows
private theorem box27658_14_gram221_run0_eq : (box27658_14_gram195_right.bind (run row27658Orientation.signs 7 0xb740b083b3844371807132707310)) = box27658_14_gram221_run0 := by decide +kernel

private theorem box27658_14_gram221_run : box27658_14_gram195_right.bind (run row27658Orientation.signs 7 0xb740b083b3844371807132707310) = box27658_14_gram221_run0 :=
  box27658_14_gram221_run0_eq

private def box27658_14_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram221_run0 0 0 1 7 (-79598650570950) false).map Grid.toRows)
private def box27658_14_gram221_left : Option (Grid 12) := box27658_14_gram221_leftRows.map Grid.ofRows
private theorem box27658_14_gram221_left_eq : splitChild? row27658Orientation.signs box27658_14_gram221_run0 0 0 1 7 (-79598650570950) false = box27658_14_gram221_left := by decide +kernel

private def box27658_14_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram221_run0 0 0 1 7 (-79598650570950) true).map Grid.toRows)
private def box27658_14_gram221_right : Option (Grid 12) := box27658_14_gram221_rightRows.map Grid.ofRows
private theorem box27658_14_gram221_right_eq : splitChild? row27658Orientation.signs box27658_14_gram221_run0 0 0 1 7 (-79598650570950) true = box27658_14_gram221_right := by decide +kernel

private def box27658_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram221_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_14_gram222_run0 : Option (Grid 12) := box27658_14_gram222_run0Rows.map Grid.ofRows
private theorem box27658_14_gram222_run0_eq : (box27658_14_gram221_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_14_gram222_run0 := by decide +kernel

private theorem box27658_14_gram222_run : box27658_14_gram221_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_14_gram222_run0 :=
  box27658_14_gram222_run0_eq

def box27658_14_gram222 : Tree 12 := .close 1 0x7210
private theorem box27658_14_gram222_checked : box27658_14_gram222.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram221_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram222_run (by decide +kernel)

private def box27658_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram221_right.bind (run row27658Orientation.signs 18 0x65bab695b593954090536532b290954052739253905353414031b384b084547143715071))).map Grid.toRows)
private def box27658_14_gram223_run0 : Option (Grid 12) := box27658_14_gram223_run0Rows.map Grid.ofRows
private theorem box27658_14_gram223_run0_eq : (box27658_14_gram221_right.bind (run row27658Orientation.signs 18 0x65bab695b593954090536532b290954052739253905353414031b384b084547143715071)) = box27658_14_gram223_run0 := by decide +kernel

private theorem box27658_14_gram223_run : box27658_14_gram221_right.bind (run row27658Orientation.signs 18 0x65bab695b593954090536532b290954052739253905353414031b384b084547143715071) = box27658_14_gram223_run0 :=
  box27658_14_gram223_run0_eq

private def box27658_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram223_run0 0 0 0 7 (128902288974150) false).map Grid.toRows)
private def box27658_14_gram223_left : Option (Grid 12) := box27658_14_gram223_leftRows.map Grid.ofRows
private theorem box27658_14_gram223_left_eq : splitChild? row27658Orientation.signs box27658_14_gram223_run0 0 0 0 7 (128902288974150) false = box27658_14_gram223_left := by decide +kernel

private def box27658_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram223_run0 0 0 0 7 (128902288974150) true).map Grid.toRows)
private def box27658_14_gram223_right : Option (Grid 12) := box27658_14_gram223_rightRows.map Grid.ofRows
private theorem box27658_14_gram223_right_eq : splitChild? row27658Orientation.signs box27658_14_gram223_run0 0 0 0 7 (128902288974150) true = box27658_14_gram223_right := by decide +kernel

private def box27658_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram223_left.bind (run row27658Orientation.signs 25 0x65bab695b593b193b59095409140905395409053653295405273905353414031b38491748673617376324371327097407310))).map Grid.toRows)
private def box27658_14_gram224_run0 : Option (Grid 12) := box27658_14_gram224_run0Rows.map Grid.ofRows
private theorem box27658_14_gram224_run0_eq : (box27658_14_gram223_left.bind (run row27658Orientation.signs 25 0x65bab695b593b193b59095409140905395409053653295405273905353414031b38491748673617376324371327097407310)) = box27658_14_gram224_run0 := by decide +kernel

private theorem box27658_14_gram224_run : box27658_14_gram223_left.bind (run row27658Orientation.signs 25 0x65bab695b593b193b59095409140905395409053653295405273905353414031b38491748673617376324371327097407310) = box27658_14_gram224_run0 :=
  box27658_14_gram224_run0_eq

private def box27658_14_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram224_run0 0 0 1 7 (-75696514588139) false).map Grid.toRows)
private def box27658_14_gram224_left : Option (Grid 12) := box27658_14_gram224_leftRows.map Grid.ofRows
private theorem box27658_14_gram224_left_eq : splitChild? row27658Orientation.signs box27658_14_gram224_run0 0 0 1 7 (-75696514588139) false = box27658_14_gram224_left := by decide +kernel

private def box27658_14_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram224_run0 0 0 1 7 (-75696514588139) true).map Grid.toRows)
private def box27658_14_gram224_right : Option (Grid 12) := box27658_14_gram224_rightRows.map Grid.ofRows
private theorem box27658_14_gram224_right_eq : splitChild? row27658Orientation.signs box27658_14_gram224_run0 0 0 1 7 (-75696514588139) true = box27658_14_gram224_right := by decide +kernel

private def box27658_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram224_left.bind (run row27658Orientation.signs 32 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b490827065bab5a6b6a5b2a5b695a395a265a165b184b084b593b193b08365735273817361732173807390539143a1527632847154715371437150714071327021707310))).map Grid.toRows)
private def box27658_14_gram225_run0 : Option (Grid 12) := box27658_14_gram225_run0Rows.map Grid.ofRows
private theorem box27658_14_gram225_run0_eq : (box27658_14_gram224_left.bind (run row27658Orientation.signs 32 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b490827065bab5a6b6a5b2a5b695a395a265a165b184b084b593b193b08365735273817361732173807390539143a1527632847154715371437150714071327021707310)) = box27658_14_gram225_run0 := by decide +kernel

private def box27658_14_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram225_run0.bind (run row27658Orientation.signs 27 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b4908270))).map Grid.toRows)
private def box27658_14_gram225_run32 : Option (Grid 12) := box27658_14_gram225_run32Rows.map Grid.ofRows
private theorem box27658_14_gram225_run32_eq : (box27658_14_gram225_run0.bind (run row27658Orientation.signs 27 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b4908270)) = box27658_14_gram225_run32 := by decide +kernel

private theorem box27658_14_gram225_run : box27658_14_gram224_left.bind (run row27658Orientation.signs 59 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b490827065bab5a6b6a5b2a5b695a395a265a165b184b084b593b193b08365735273817361732173807390539143a1527632847154715371437150714071327021707310) = box27658_14_gram225_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b490827065bab5a6b6a5b2a5b695a395a265a165b184b084b593b193b08365735273817361732173807390539143a1527632847154715371437150714071327021707310 box27658_14_gram225_run0_eq (box27658_14_gram225_run32_eq)

def box27658_14_gram225 : Tree 12 := .close 59 0xa065a0b4b06465a36493b0836573a463a45364536053a3b2b352a3526352a0526052b28164718271a451534150414031a321b490827065bab5a6b6a5b2a5b695a395a265a165b184b084b593b193b08365735273817361732173807390539143a1527632847154715371437150714071327021707310
private theorem box27658_14_gram225_checked : box27658_14_gram225.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram224_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram225_run (by decide +kernel)

private def box27658_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram224_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b1939253905365325031b590b49097409540914065bab6959174b593b083527390536532b78153415041403197409540b384b1849053613284715471437150712170))).map Grid.toRows)
private def box27658_14_gram226_run0 : Option (Grid 12) := box27658_14_gram226_run0Rows.map Grid.ofRows
private theorem box27658_14_gram226_run0_eq : (box27658_14_gram224_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b1939253905365325031b590b49097409540914065bab6959174b593b083527390536532b78153415041403197409540b384b1849053613284715471437150712170)) = box27658_14_gram226_run0 := by decide +kernel

private def box27658_14_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram226_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b193))).map Grid.toRows)
private def box27658_14_gram226_run32 : Option (Grid 12) := box27658_14_gram226_run32Rows.map Grid.ofRows
private theorem box27658_14_gram226_run32_eq : (box27658_14_gram226_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b193)) = box27658_14_gram226_run32 := by decide +kernel

private def box27658_14_gram226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram226_run32.bind (run row27658Orientation.signs 12 0xb186b176b6a5617586b4b593b193b683b352635276326532))).map Grid.toRows)
private def box27658_14_gram226_run64 : Option (Grid 12) := box27658_14_gram226_run64Rows.map Grid.ofRows
private theorem box27658_14_gram226_run64_eq : (box27658_14_gram226_run32.bind (run row27658Orientation.signs 12 0xb186b176b6a5617586b4b593b193b683b352635276326532)) = box27658_14_gram226_run64 := by decide +kernel

private theorem box27658_14_gram226_run : box27658_14_gram224_right.bind (run row27658Orientation.signs 76 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b1939253905365325031b590b49097409540914065bab6959174b593b083527390536532b78153415041403197409540b384b1849053613284715471437150712170) = box27658_14_gram226_run64 :=
  run_from_eq row27658Orientation.signs 32 44 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b1939253905365325031b590b49097409540914065bab6959174b593b083527390536532b78153415041403197409540b384b1849053613284715471437150712170 box27658_14_gram226_run0_eq (run_from_eq row27658Orientation.signs 32 12 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b193 box27658_14_gram226_run32_eq (box27658_14_gram226_run64_eq))

def box27658_14_gram226 : Tree 12 := .close 76 0xb186b176b6a5617586b4b593b193b683b35263527632653286b1b671867164975297b5a6b29652969176b6a576956395329564756175976592659174b593b193b6719740954065ba61759174b67165bab6956175b593b1939253905365325031b590b49097409540914065bab6959174b593b083527390536532b78153415041403197409540b384b1849053613284715471437150712170
private theorem box27658_14_gram226_checked : box27658_14_gram226.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram224_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram226_run (by decide +kernel)

def box27658_14_gram224 : Tree 12 := .split 25 0x65bab695b593b193b59095409140905395409053653295405273905353414031b38491748673617376324371327097407310 1 7 (-75696514588139) box27658_14_gram225 box27658_14_gram226
private theorem box27658_14_gram224_checked : box27658_14_gram224.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram223_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram224_run box27658_14_gram224_left_eq box27658_14_gram224_right_eq box27658_14_gram225_checked box27658_14_gram226_checked

private def box27658_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram223_right.bind (run row27658Orientation.signs 19 0x21b8b2a5a265b184b593b1936573827352738173914376325371437182703270217071307310))).map Grid.toRows)
private def box27658_14_gram227_run0 : Option (Grid 12) := box27658_14_gram227_run0Rows.map Grid.ofRows
private theorem box27658_14_gram227_run0_eq : (box27658_14_gram223_right.bind (run row27658Orientation.signs 19 0x21b8b2a5a265b184b593b1936573827352738173914376325371437182703270217071307310)) = box27658_14_gram227_run0 := by decide +kernel

private theorem box27658_14_gram227_run : box27658_14_gram223_right.bind (run row27658Orientation.signs 19 0x21b8b2a5a265b184b593b1936573827352738173914376325371437182703270217071307310) = box27658_14_gram227_run0 :=
  box27658_14_gram227_run0_eq

def box27658_14_gram227 : Tree 12 := .close 19 0x21b8b2a5a265b184b593b1936573827352738173914376325371437182703270217071307310
private theorem box27658_14_gram227_checked : box27658_14_gram227.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram223_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram227_run (by decide +kernel)

def box27658_14_gram223 : Tree 12 := .split 18 0x65bab695b593954090536532b290954052739253905353414031b384b084547143715071 0 7 (128902288974150) box27658_14_gram224 box27658_14_gram227
private theorem box27658_14_gram223_checked : box27658_14_gram223.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram221_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram223_run box27658_14_gram223_left_eq box27658_14_gram223_right_eq box27658_14_gram224_checked box27658_14_gram227_checked

def box27658_14_gram221 : Tree 12 := .split 7 0xb740b083b3844371807132707310 1 7 (-79598650570950) box27658_14_gram222 box27658_14_gram223
theorem box27658_14_gram221_checked : box27658_14_gram221.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram195_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram221_run box27658_14_gram221_left_eq box27658_14_gram221_right_eq box27658_14_gram222_checked box27658_14_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
