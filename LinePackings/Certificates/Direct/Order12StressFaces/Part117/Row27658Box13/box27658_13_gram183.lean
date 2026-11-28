module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram182_left.bind (run row27658Orientation.signs 16 0x9140954097538541534140319540b38486727632547143718071507132707310))).map Grid.toRows)
private def box27658_13_gram183_run0 : Option (Grid 12) := box27658_13_gram183_run0Rows.map Grid.ofRows
private theorem box27658_13_gram183_run0_eq : (box27658_13_gram182_left.bind (run row27658Orientation.signs 16 0x9140954097538541534140319540b38486727632547143718071507132707310)) = box27658_13_gram183_run0 := by decide +kernel

private theorem box27658_13_gram183_run : box27658_13_gram182_left.bind (run row27658Orientation.signs 16 0x9140954097538541534140319540b38486727632547143718071507132707310) = box27658_13_gram183_run0 :=
  box27658_13_gram183_run0_eq

private def box27658_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram183_run0 0 0 0 7 (119029268621875) false).map Grid.toRows)
private def box27658_13_gram183_left : Option (Grid 12) := box27658_13_gram183_leftRows.map Grid.ofRows
private theorem box27658_13_gram183_left_eq : splitChild? row27658Orientation.signs box27658_13_gram183_run0 0 0 0 7 (119029268621875) false = box27658_13_gram183_left := by decide +kernel

private def box27658_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram183_run0 0 0 0 7 (119029268621875) true).map Grid.toRows)
private def box27658_13_gram183_right : Option (Grid 12) := box27658_13_gram183_rightRows.map Grid.ofRows
private theorem box27658_13_gram183_right_eq : splitChild? row27658Orientation.signs box27658_13_gram183_run0 0 0 0 7 (119029268621875) true = box27658_13_gram183_right := by decide +kernel

private def box27658_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram183_left.bind (run row27658Orientation.signs 12 0xb1939174974090539540b740b08390534031b38443717310))).map Grid.toRows)
private def box27658_13_gram184_run0 : Option (Grid 12) := box27658_13_gram184_run0Rows.map Grid.ofRows
private theorem box27658_13_gram184_run0_eq : (box27658_13_gram183_left.bind (run row27658Orientation.signs 12 0xb1939174974090539540b740b08390534031b38443717310)) = box27658_13_gram184_run0 := by decide +kernel

private theorem box27658_13_gram184_run : box27658_13_gram183_left.bind (run row27658Orientation.signs 12 0xb1939174974090539540b740b08390534031b38443717310) = box27658_13_gram184_run0 :=
  box27658_13_gram184_run0_eq

private def box27658_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram184_run0 0 0 1 7 (-83739691704400) false).map Grid.toRows)
private def box27658_13_gram184_left : Option (Grid 12) := box27658_13_gram184_leftRows.map Grid.ofRows
private theorem box27658_13_gram184_left_eq : splitChild? row27658Orientation.signs box27658_13_gram184_run0 0 0 1 7 (-83739691704400) false = box27658_13_gram184_left := by decide +kernel

private def box27658_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram184_run0 0 0 1 7 (-83739691704400) true).map Grid.toRows)
private def box27658_13_gram184_right : Option (Grid 12) := box27658_13_gram184_rightRows.map Grid.ofRows
private theorem box27658_13_gram184_right_eq : splitChild? row27658Orientation.signs box27658_13_gram184_run0 0 0 1 7 (-83739691704400) true = box27658_13_gram184_right := by decide +kernel

private def box27658_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram184_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5b69586756175b593b193867376539540914065bab695b59365739053534140318621b7409540b384617350739053914376328571547153714371827150714071327021707310))).map Grid.toRows)
private def box27658_13_gram185_run0 : Option (Grid 12) := box27658_13_gram185_run0Rows.map Grid.ofRows
private theorem box27658_13_gram185_run0_eq : (box27658_13_gram184_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5b69586756175b593b193867376539540914065bab695b59365739053534140318621b7409540b384617350739053914376328571547153714371827150714071327021707310)) = box27658_13_gram185_run0 := by decide +kernel

private def box27658_13_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram185_run0.bind (run row27658Orientation.signs 6 0xb186b176b6a5b69586756175))).map Grid.toRows)
private def box27658_13_gram185_run32 : Option (Grid 12) := box27658_13_gram185_run32Rows.map Grid.ofRows
private theorem box27658_13_gram185_run32_eq : (box27658_13_gram185_run0.bind (run row27658Orientation.signs 6 0xb186b176b6a5b69586756175)) = box27658_13_gram185_run32 := by decide +kernel

private theorem box27658_13_gram185_run : box27658_13_gram184_left.bind (run row27658Orientation.signs 38 0xb186b176b6a5b69586756175b593b193867376539540914065bab695b59365739053534140318621b7409540b384617350739053914376328571547153714371827150714071327021707310) = box27658_13_gram185_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb186b176b6a5b69586756175b593b193867376539540914065bab695b59365739053534140318621b7409540b384617350739053914376328571547153714371827150714071327021707310 box27658_13_gram185_run0_eq (box27658_13_gram185_run32_eq)

def box27658_13_gram185 : Tree 12 := .close 38 0xb186b176b6a5b69586756175b593b193867376539540914065bab695b59365739053534140318621b7409540b384617350739053914376328571547153714371827150714071327021707310
private theorem box27658_13_gram185_checked : box27658_13_gram185.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram184_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram185_run (by decide +kernel)

private def box27658_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram184_right.bind (run row27658Orientation.signs 17 0x65bab695b5939053954090535031b781534140319540b384b1848471547143715071))).map Grid.toRows)
private def box27658_13_gram186_run0 : Option (Grid 12) := box27658_13_gram186_run0Rows.map Grid.ofRows
private theorem box27658_13_gram186_run0_eq : (box27658_13_gram184_right.bind (run row27658Orientation.signs 17 0x65bab695b5939053954090535031b781534140319540b384b1848471547143715071)) = box27658_13_gram186_run0 := by decide +kernel

private theorem box27658_13_gram186_run : box27658_13_gram184_right.bind (run row27658Orientation.signs 17 0x65bab695b5939053954090535031b781534140319540b384b1848471547143715071) = box27658_13_gram186_run0 :=
  box27658_13_gram186_run0_eq

private def box27658_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram186_run0 0 0 0 7 (116418608065461) false).map Grid.toRows)
private def box27658_13_gram186_left : Option (Grid 12) := box27658_13_gram186_leftRows.map Grid.ofRows
private theorem box27658_13_gram186_left_eq : splitChild? row27658Orientation.signs box27658_13_gram186_run0 0 0 0 7 (116418608065461) false = box27658_13_gram186_left := by decide +kernel

private def box27658_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram186_run0 0 0 0 7 (116418608065461) true).map Grid.toRows)
private def box27658_13_gram186_right : Option (Grid 12) := box27658_13_gram186_rightRows.map Grid.ofRows
private theorem box27658_13_gram186_right_eq : splitChild? row27658Orientation.signs box27658_13_gram186_run0 0 0 0 7 (116418608065461) true = box27658_13_gram186_right := by decide +kernel

private def box27658_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram186_left.bind (run row27658Orientation.signs 32 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175b593b19365326132954065bab69591742174b59352739053653253415041987042709740954065bab695b3845074657352737632437140714231327021707310))).map Grid.toRows)
private def box27658_13_gram187_run0 : Option (Grid 12) := box27658_13_gram187_run0Rows.map Grid.ofRows
private theorem box27658_13_gram187_run0_eq : (box27658_13_gram186_left.bind (run row27658Orientation.signs 32 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175b593b19365326132954065bab69591742174b59352739053653253415041987042709740954065bab695b3845074657352737632437140714231327021707310)) = box27658_13_gram187_run0 := by decide +kernel

private def box27658_13_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram187_run0.bind (run row27658Orientation.signs 31 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175))).map Grid.toRows)
private def box27658_13_gram187_run32 : Option (Grid 12) := box27658_13_gram187_run32Rows.map Grid.ofRows
private theorem box27658_13_gram187_run32_eq : (box27658_13_gram187_run0.bind (run row27658Orientation.signs 31 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175)) = box27658_13_gram187_run32 := by decide +kernel

private theorem box27658_13_gram187_run : box27658_13_gram186_left.bind (run row27658Orientation.signs 63 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175b593b19365326132954065bab69591742174b59352739053653253415041987042709740954065bab695b3845074657352737632437140714231327021707310) = box27658_13_gram187_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175b593b19365326132954065bab69591742174b59352739053653253415041987042709740954065bab695b3845074657352737632437140714231327021707310 box27658_13_gram187_run0_eq (box27658_13_gram187_run32_eq)

def box27658_13_gram187 : Tree 12 := .close 63 0x605360725362765165ba63b9b3a66175a365b683a352635286b1b6718671a32165ba86b9b5a6b6a56175a265b671a35165ba6175a165b67165bab6956175b593b19365326132954065bab69591742174b59352739053653253415041987042709740954065bab695b3845074657352737632437140714231327021707310
private theorem box27658_13_gram187_checked : box27658_13_gram187.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram186_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram187_run (by decide +kernel)

private def box27658_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram186_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b46493b193b683635286716471b49065ba86b9b5a6b6a5b69561759174b593b0835273653253414031987098409740954065bab695b384b08465735273617380739053763243715071407132707310))).map Grid.toRows)
private def box27658_13_gram188_run0 : Option (Grid 12) := box27658_13_gram188_run0Rows.map Grid.ofRows
private theorem box27658_13_gram188_run0_eq : (box27658_13_gram186_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b46493b193b683635286716471b49065ba86b9b5a6b6a5b69561759174b593b0835273653253414031987098409740954065bab695b384b08465735273617380739053763243715071407132707310)) = box27658_13_gram188_run0 := by decide +kernel

private def box27658_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram188_run0.bind (run row27658Orientation.signs 13 0xb186b1768176b6a5617586b46493b193b683635286716471b490))).map Grid.toRows)
private def box27658_13_gram188_run32 : Option (Grid 12) := box27658_13_gram188_run32Rows.map Grid.ofRows
private theorem box27658_13_gram188_run32_eq : (box27658_13_gram188_run0.bind (run row27658Orientation.signs 13 0xb186b1768176b6a5617586b46493b193b683635286716471b490)) = box27658_13_gram188_run32 := by decide +kernel

private theorem box27658_13_gram188_run : box27658_13_gram186_right.bind (run row27658Orientation.signs 45 0xb186b1768176b6a5617586b46493b193b683635286716471b49065ba86b9b5a6b6a5b69561759174b593b0835273653253414031987098409740954065bab695b384b08465735273617380739053763243715071407132707310) = box27658_13_gram188_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xb186b1768176b6a5617586b46493b193b683635286716471b49065ba86b9b5a6b6a5b69561759174b593b0835273653253414031987098409740954065bab695b384b08465735273617380739053763243715071407132707310 box27658_13_gram188_run0_eq (box27658_13_gram188_run32_eq)

def box27658_13_gram188 : Tree 12 := .close 45 0xb186b1768176b6a5617586b46493b193b683635286716471b49065ba86b9b5a6b6a5b69561759174b593b0835273653253414031987098409740954065bab695b384b08465735273617380739053763243715071407132707310
private theorem box27658_13_gram188_checked : box27658_13_gram188.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram186_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram188_run (by decide +kernel)

def box27658_13_gram186 : Tree 12 := .split 17 0x65bab695b5939053954090535031b781534140319540b384b1848471547143715071 0 7 (116418608065461) box27658_13_gram187 box27658_13_gram188
private theorem box27658_13_gram186_checked : box27658_13_gram186.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram184_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram186_run box27658_13_gram186_left_eq box27658_13_gram186_right_eq box27658_13_gram187_checked box27658_13_gram188_checked

def box27658_13_gram184 : Tree 12 := .split 12 0xb1939174974090539540b740b08390534031b38443717310 1 7 (-83739691704400) box27658_13_gram185 box27658_13_gram186
private theorem box27658_13_gram184_checked : box27658_13_gram184.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram183_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram184_run box27658_13_gram184_left_eq box27658_13_gram184_right_eq box27658_13_gram185_checked box27658_13_gram186_checked

private def box27658_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram183_right.bind (run row27658Orientation.signs 32 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b59392539053503142709740954065bab593b083b673657352739053b781b2815341423140318270b7409540b384b084b193b283b083217380739053914376324371507140718270327021707310))).map Grid.toRows)
private def box27658_13_gram189_run0 : Option (Grid 12) := box27658_13_gram189_run0Rows.map Grid.ofRows
private theorem box27658_13_gram189_run0_eq : (box27658_13_gram183_right.bind (run row27658Orientation.signs 32 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b59392539053503142709740954065bab593b083b673657352739053b781b2815341423140318270b7409540b384b084b193b283b083217380739053914376324371507140718270327021707310)) = box27658_13_gram189_run0 := by decide +kernel

private def box27658_13_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram189_run0.bind (run row27658Orientation.signs 32 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b593925390535031427097409540))).map Grid.toRows)
private def box27658_13_gram189_run32 : Option (Grid 12) := box27658_13_gram189_run32Rows.map Grid.ofRows
private theorem box27658_13_gram189_run32_eq : (box27658_13_gram189_run0.bind (run row27658Orientation.signs 32 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b593925390535031427097409540)) = box27658_13_gram189_run32 := by decide +kernel

private def box27658_13_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram189_run32.bind (run row27658Orientation.signs 4 0xb5a2b532b281a296))).map Grid.toRows)
private def box27658_13_gram189_run64 : Option (Grid 12) := box27658_13_gram189_run64Rows.map Grid.ofRows
private theorem box27658_13_gram189_run64_eq : (box27658_13_gram189_run32.bind (run row27658Orientation.signs 4 0xb5a2b532b281a296)) = box27658_13_gram189_run64 := by decide +kernel

private theorem box27658_13_gram189_run : box27658_13_gram183_right.bind (run row27658Orientation.signs 68 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b59392539053503142709740954065bab593b083b673657352739053b781b2815341423140318270b7409540b384b084b193b283b083217380739053914376324371507140718270327021707310) = box27658_13_gram189_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b59392539053503142709740954065bab593b083b673657352739053b781b2815341423140318270b7409540b384b084b193b283b083217380739053914376324371507140718270327021707310 box27658_13_gram189_run0_eq (run_from_eq row27658Orientation.signs 32 4 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b593925390535031427097409540 box27658_13_gram189_run32_eq (box27658_13_gram189_run64_eq))

def box27658_13_gram189 : Tree 12 := .close 68 0xb5a2b532b281a296b2a5b1a2a152a950b5a6a296b6a5b2a5a265b284b593b19392539053a952a052b4909540914065baa9b6b6a5b695a2659174b59392539053503142709740954065bab593b083b673657352739053b781b2815341423140318270b7409540b384b084b193b283b083217380739053914376324371507140718270327021707310
private theorem box27658_13_gram189_checked : box27658_13_gram189.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram183_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram189_run (by decide +kernel)

def box27658_13_gram183 : Tree 12 := .split 16 0x9140954097538541534140319540b38486727632547143718071507132707310 0 7 (119029268621875) box27658_13_gram184 box27658_13_gram189
theorem box27658_13_gram183_checked : box27658_13_gram183.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram182_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram183_run box27658_13_gram183_left_eq box27658_13_gram183_right_eq box27658_13_gram184_checked box27658_13_gram189_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
