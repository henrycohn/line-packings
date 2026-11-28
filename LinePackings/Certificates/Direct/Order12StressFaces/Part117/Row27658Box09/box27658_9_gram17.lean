module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram16_left.bind (run row27658Orientation.signs 10 0x21303210507386532130b0839173807332707310))).map Grid.toRows)
private def box27658_9_gram17_run0 : Option (Grid 12) := box27658_9_gram17_run0Rows.map Grid.ofRows
private theorem box27658_9_gram17_run0_eq : (box27658_9_gram16_left.bind (run row27658Orientation.signs 10 0x21303210507386532130b0839173807332707310)) = box27658_9_gram17_run0 := by decide +kernel

private theorem box27658_9_gram17_run : box27658_9_gram16_left.bind (run row27658Orientation.signs 10 0x21303210507386532130b0839173807332707310) = box27658_9_gram17_run0 :=
  box27658_9_gram17_run0_eq

private def box27658_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram17_run0 0 0 1 7 (-123126340382749) false).map Grid.toRows)
private def box27658_9_gram17_left : Option (Grid 12) := box27658_9_gram17_leftRows.map Grid.ofRows
private theorem box27658_9_gram17_left_eq : splitChild? row27658Orientation.signs box27658_9_gram17_run0 0 0 1 7 (-123126340382749) false = box27658_9_gram17_left := by decide +kernel

private def box27658_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram17_run0 0 0 1 7 (-123126340382749) true).map Grid.toRows)
private def box27658_9_gram17_right : Option (Grid 12) := box27658_9_gram17_rightRows.map Grid.ofRows
private theorem box27658_9_gram17_right_eq : splitChild? row27658Orientation.signs box27658_9_gram17_run0 0 0 1 7 (-123126340382749) true = box27658_9_gram17_right := by decide +kernel

private def box27658_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram17_left.bind (run row27658Orientation.signs 10 0xb084907397405073547143718271807140717310))).map Grid.toRows)
private def box27658_9_gram18_run0 : Option (Grid 12) := box27658_9_gram18_run0Rows.map Grid.ofRows
private theorem box27658_9_gram18_run0_eq : (box27658_9_gram17_left.bind (run row27658Orientation.signs 10 0xb084907397405073547143718271807140717310)) = box27658_9_gram18_run0 := by decide +kernel

private theorem box27658_9_gram18_run : box27658_9_gram17_left.bind (run row27658Orientation.signs 10 0xb084907397405073547143718271807140717310) = box27658_9_gram18_run0 :=
  box27658_9_gram18_run0_eq

private def box27658_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram18_run0 0 0 0 7 (59726870810909) false).map Grid.toRows)
private def box27658_9_gram18_left : Option (Grid 12) := box27658_9_gram18_leftRows.map Grid.ofRows
private theorem box27658_9_gram18_left_eq : splitChild? row27658Orientation.signs box27658_9_gram18_run0 0 0 0 7 (59726870810909) false = box27658_9_gram18_left := by decide +kernel

private def box27658_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram18_run0 0 0 0 7 (59726870810909) true).map Grid.toRows)
private def box27658_9_gram18_right : Option (Grid 12) := box27658_9_gram18_rightRows.map Grid.ofRows
private theorem box27658_9_gram18_right_eq : splitChild? row27658Orientation.signs box27658_9_gram18_run0 0 0 0 7 (59726870810909) true = box27658_9_gram18_right := by decide +kernel

private def box27658_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram18_left.bind (run row27658Orientation.signs 25 0xa397b193915292709170a95097409540b38490734051435097403210a0525271507140715021b29092703270217097407310))).map Grid.toRows)
private def box27658_9_gram19_run0 : Option (Grid 12) := box27658_9_gram19_run0Rows.map Grid.ofRows
private theorem box27658_9_gram19_run0_eq : (box27658_9_gram18_left.bind (run row27658Orientation.signs 25 0xa397b193915292709170a95097409540b38490734051435097403210a0525271507140715021b29092703270217097407310)) = box27658_9_gram19_run0 := by decide +kernel

private theorem box27658_9_gram19_run : box27658_9_gram18_left.bind (run row27658Orientation.signs 25 0xa397b193915292709170a95097409540b38490734051435097403210a0525271507140715021b29092703270217097407310) = box27658_9_gram19_run0 :=
  box27658_9_gram19_run0_eq

private def box27658_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram19_run0 0 0 1 7 (-127253331888146) false).map Grid.toRows)
private def box27658_9_gram19_left : Option (Grid 12) := box27658_9_gram19_leftRows.map Grid.ofRows
private theorem box27658_9_gram19_left_eq : splitChild? row27658Orientation.signs box27658_9_gram19_run0 0 0 1 7 (-127253331888146) false = box27658_9_gram19_left := by decide +kernel

private def box27658_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram19_run0 0 0 1 7 (-127253331888146) true).map Grid.toRows)
private def box27658_9_gram19_right : Option (Grid 12) := box27658_9_gram19_rightRows.map Grid.ofRows
private theorem box27658_9_gram19_right_eq : splitChild? row27658Orientation.signs box27658_9_gram19_run0 0 0 1 7 (-127253331888146) true = box27658_9_gram19_right := by decide +kernel

private def box27658_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram19_left.bind (run row27658Orientation.signs 32 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b59376324251405185415341b6219870847043709270a9509740954032106397b384b19391739073807376326132b281547143718271527180715071502121707310))).map Grid.toRows)
private def box27658_9_gram20_run0 : Option (Grid 12) := box27658_9_gram20_run0Rows.map Grid.ofRows
private theorem box27658_9_gram20_run0_eq : (box27658_9_gram19_left.bind (run row27658Orientation.signs 32 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b59376324251405185415341b6219870847043709270a9509740954032106397b384b19391739073807376326132b281547143718271527180715071502121707310)) = box27658_9_gram20_run0 := by decide +kernel

private def box27658_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram20_run0.bind (run row27658Orientation.signs 32 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b593))).map Grid.toRows)
private def box27658_9_gram20_run32 : Option (Grid 12) := box27658_9_gram20_run32Rows.map Grid.ofRows
private theorem box27658_9_gram20_run32_eq : (box27658_9_gram20_run0.bind (run row27658Orientation.signs 32 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b593)) = box27658_9_gram20_run32 := by decide +kernel

private def box27658_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram20_run32.bind (run row27658Orientation.signs 14 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621))).map Grid.toRows)
private def box27658_9_gram20_run64 : Option (Grid 12) := box27658_9_gram20_run64Rows.map Grid.ofRows
private theorem box27658_9_gram20_run64_eq : (box27658_9_gram20_run32.bind (run row27658Orientation.signs 14 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621)) = box27658_9_gram20_run64 := by decide +kernel

private theorem box27658_9_gram20_run : box27658_9_gram19_left.bind (run row27658Orientation.signs 78 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b59376324251405185415341b6219870847043709270a9509740954032106397b384b19391739073807376326132b281547143718271527180715071502121707310) = box27658_9_gram20_run64 :=
  run_from_eq row27658Orientation.signs 32 46 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b59376324251405185415341b6219870847043709270a9509740954032106397b384b19391739073807376326132b281547143718271527180715071502121707310 box27658_9_gram20_run0_eq (run_from_eq row27658Orientation.signs 32 14 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b593 box27658_9_gram20_run32_eq (box27658_9_gram20_run64_eq))

def box27658_9_gram20 : Tree 12 := .close 78 0xa18686a5a1756175a8b465a3a763a453a352763265326132a8218621b490a8b9a3b96397a496a296b3a5b0a5a175b084b5939073a7637653a9526452a3526152a0527632653261325341974095408530431065baa3b96397a296b59376324251405185415341b6219870847043709270a9509740954032106397b384b19391739073807376326132b281547143718271527180715071502121707310
private theorem box27658_9_gram20_checked : box27658_9_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram20_run (by decide +kernel)

private def box27658_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram19_right.bind (run row27658Orientation.signs 32 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4b384b08481938273907376326132405176219870847092709170a950a45043509740954032106397907380737632613254715271507140715021327021707310))).map Grid.toRows)
private def box27658_9_gram21_run0 : Option (Grid 12) := box27658_9_gram21_run0Rows.map Grid.ofRows
private theorem box27658_9_gram21_run0_eq : (box27658_9_gram19_right.bind (run row27658Orientation.signs 32 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4b384b08481938273907376326132405176219870847092709170a950a45043509740954032106397907380737632613254715271507140715021327021707310)) = box27658_9_gram21_run0 := by decide +kernel

private def box27658_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram21_run0.bind (run row27658Orientation.signs 32 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4))).map Grid.toRows)
private def box27658_9_gram21_run32 : Option (Grid 12) := box27658_9_gram21_run32Rows.map Grid.ofRows
private theorem box27658_9_gram21_run32_eq : (box27658_9_gram21_run0.bind (run row27658Orientation.signs 32 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4)) = box27658_9_gram21_run32 := by decide +kernel

private theorem box27658_9_gram21_run : box27658_9_gram19_right.bind (run row27658Orientation.signs 64 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4b384b08481938273907376326132405176219870847092709170a950a45043509740954032106397907380737632613254715271507140715021327021707310) = box27658_9_gram21_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4b384b08481938273907376326132405176219870847092709170a950a45043509740954032106397907380737632613254715271507140715021327021707310 box27658_9_gram21_run0_eq (box27658_9_gram21_run32_eq)

def box27658_9_gram21 : Tree 12 := .close 64 0x105353a2a281a26161a8a387a796a175a8b48193a763a753a453a952a35276326132534186219870847043709270a450435097409540a8b9a3b96397a296a0b4b384b08481938273907376326132405176219870847092709170a950a45043509740954032106397907380737632613254715271507140715021327021707310
private theorem box27658_9_gram21_checked : box27658_9_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram21_run (by decide +kernel)

def box27658_9_gram19 : Tree 12 := .split 25 0xa397b193915292709170a95097409540b38490734051435097403210a0525271507140715021b29092703270217097407310 1 7 (-127253331888146) box27658_9_gram20 box27658_9_gram21
private theorem box27658_9_gram19_checked : box27658_9_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram19_run box27658_9_gram19_left_eq box27658_9_gram19_right_eq box27658_9_gram20_checked box27658_9_gram21_checked

private def box27658_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram18_right.bind (run row27658Orientation.signs 25 0xb193917097406397b384907340314370974090734031437097409173a0527632405140315021b29043709270327021707310))).map Grid.toRows)
private def box27658_9_gram22_run0 : Option (Grid 12) := box27658_9_gram22_run0Rows.map Grid.ofRows
private theorem box27658_9_gram22_run0_eq : (box27658_9_gram18_right.bind (run row27658Orientation.signs 25 0xb193917097406397b384907340314370974090734031437097409173a0527632405140315021b29043709270327021707310)) = box27658_9_gram22_run0 := by decide +kernel

private theorem box27658_9_gram22_run : box27658_9_gram18_right.bind (run row27658Orientation.signs 25 0xb193917097406397b384907340314370974090734031437097409173a0527632405140315021b29043709270327021707310) = box27658_9_gram22_run0 :=
  box27658_9_gram22_run0_eq

private def box27658_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram22_run0 0 0 1 7 (-127253331888146) false).map Grid.toRows)
private def box27658_9_gram22_left : Option (Grid 12) := box27658_9_gram22_leftRows.map Grid.ofRows
private theorem box27658_9_gram22_left_eq : splitChild? row27658Orientation.signs box27658_9_gram22_run0 0 0 1 7 (-127253331888146) false = box27658_9_gram22_left := by decide +kernel

private def box27658_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram22_run0 0 0 1 7 (-127253331888146) true).map Grid.toRows)
private def box27658_9_gram22_right : Option (Grid 12) := box27658_9_gram22_rightRows.map Grid.ofRows
private theorem box27658_9_gram22_right_eq : splitChild? row27658Orientation.signs box27658_9_gram22_run0 0 0 1 7 (-127253331888146) true = box27658_9_gram22_right := by decide +kernel

private def box27658_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram22_left.bind (run row27658Orientation.signs 32 0x95639562635292709740954065ba6397b6a5b593957365735273907350737632405153414031b621974095406397b384b193917361739073507376326132b2815471437182715071534140314370327021707310))).map Grid.toRows)
private def box27658_9_gram23_run0 : Option (Grid 12) := box27658_9_gram23_run0Rows.map Grid.ofRows
private theorem box27658_9_gram23_run0_eq : (box27658_9_gram22_left.bind (run row27658Orientation.signs 32 0x95639562635292709740954065ba6397b6a5b593957365735273907350737632405153414031b621974095406397b384b193917361739073507376326132b2815471437182715071534140314370327021707310)) = box27658_9_gram23_run0 := by decide +kernel

private def box27658_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram23_run0.bind (run row27658Orientation.signs 10 0x95639562635292709740954065ba6397b6a5b593))).map Grid.toRows)
private def box27658_9_gram23_run32 : Option (Grid 12) := box27658_9_gram23_run32Rows.map Grid.ofRows
private theorem box27658_9_gram23_run32_eq : (box27658_9_gram23_run0.bind (run row27658Orientation.signs 10 0x95639562635292709740954065ba6397b6a5b593)) = box27658_9_gram23_run32 := by decide +kernel

private theorem box27658_9_gram23_run : box27658_9_gram22_left.bind (run row27658Orientation.signs 42 0x95639562635292709740954065ba6397b6a5b593957365735273907350737632405153414031b621974095406397b384b193917361739073507376326132b2815471437182715071534140314370327021707310) = box27658_9_gram23_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x95639562635292709740954065ba6397b6a5b593957365735273907350737632405153414031b621974095406397b384b193917361739073507376326132b2815471437182715071534140314370327021707310 box27658_9_gram23_run0_eq (box27658_9_gram23_run32_eq)

def box27658_9_gram23 : Tree 12 := .close 42 0x95639562635292709740954065ba6397b6a5b593957365735273907350737632405153414031b621974095406397b384b193917361739073507376326132b2815471437182715071534140314370327021707310
private theorem box27658_9_gram23_checked : box27658_9_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram23_run (by decide +kernel)

private def box27658_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram22_right.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952763292709740954065ba6397a296b593b1939073763240515341b6219270a950974095406397b384b193917376326132b2815471437152715071407191702170))).map Grid.toRows)
private def box27658_9_gram24_run0 : Option (Grid 12) := box27658_9_gram24_run0Rows.map Grid.ofRows
private theorem box27658_9_gram24_run0_eq : (box27658_9_gram22_right.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952763292709740954065ba6397a296b593b1939073763240515341b6219270a950974095406397b384b193917376326132b2815471437152715071407191702170)) = box27658_9_gram24_run0 := by decide +kernel

private def box27658_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram24_run0.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952))).map Grid.toRows)
private def box27658_9_gram24_run32 : Option (Grid 12) := box27658_9_gram24_run32Rows.map Grid.ofRows
private theorem box27658_9_gram24_run32_eq : (box27658_9_gram24_run0.bind (run row27658Orientation.signs 32 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952)) = box27658_9_gram24_run32 := by decide +kernel

private def box27658_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram24_run32.bind (run row27658Orientation.signs 6 0xa162a15261526132a2b1b281))).map Grid.toRows)
private def box27658_9_gram24_run64 : Option (Grid 12) := box27658_9_gram24_run64Rows.map Grid.ofRows
private theorem box27658_9_gram24_run64_eq : (box27658_9_gram24_run32.bind (run row27658Orientation.signs 6 0xa162a15261526132a2b1b281)) = box27658_9_gram24_run64 := by decide +kernel

private theorem box27658_9_gram24_run : box27658_9_gram22_right.bind (run row27658Orientation.signs 70 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952763292709740954065ba6397a296b593b1939073763240515341b6219270a950974095406397b384b193917376326132b2815471437152715071407191702170) = box27658_9_gram24_run64 :=
  run_from_eq row27658Orientation.signs 32 38 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952763292709740954065ba6397a296b593b1939073763240515341b6219270a950974095406397b384b193917376326132b2815471437152715071407191702170 box27658_9_gram24_run0_eq (run_from_eq row27658Orientation.signs 32 6 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952 box27658_9_gram24_run32_eq (box27658_9_gram24_run64_eq))

def box27658_9_gram24 : Tree 12 := .close 70 0xa162a15261526132a2b1b281b1a76397a796a296b7a5a17576a365a3b593b193a763a953a753b352a35291527632b281b790927097409540a3b96397a296b2a5b0849174b59390737653a952763292709740954065ba6397a296b593b1939073763240515341b6219270a950974095406397b384b193917376326132b2815471437152715071407191702170
private theorem box27658_9_gram24_checked : box27658_9_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram24_run (by decide +kernel)

def box27658_9_gram22 : Tree 12 := .split 25 0xb193917097406397b384907340314370974090734031437097409173a0527632405140315021b29043709270327021707310 1 7 (-127253331888146) box27658_9_gram23 box27658_9_gram24
private theorem box27658_9_gram22_checked : box27658_9_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram22_run box27658_9_gram22_left_eq box27658_9_gram22_right_eq box27658_9_gram23_checked box27658_9_gram24_checked

def box27658_9_gram18 : Tree 12 := .split 10 0xb084907397405073547143718271807140717310 0 7 (59726870810909) box27658_9_gram19 box27658_9_gram22
private theorem box27658_9_gram18_checked : box27658_9_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram18_run box27658_9_gram18_left_eq box27658_9_gram18_right_eq box27658_9_gram19_checked box27658_9_gram22_checked

private def box27658_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram17_right.bind (run row27658Orientation.signs 16 0xb184b19390539540b384405191704350974053103210a0525471507150212170))).map Grid.toRows)
private def box27658_9_gram25_run0 : Option (Grid 12) := box27658_9_gram25_run0Rows.map Grid.ofRows
private theorem box27658_9_gram25_run0_eq : (box27658_9_gram17_right.bind (run row27658Orientation.signs 16 0xb184b19390539540b384405191704350974053103210a0525471507150212170)) = box27658_9_gram25_run0 := by decide +kernel

private theorem box27658_9_gram25_run : box27658_9_gram17_right.bind (run row27658Orientation.signs 16 0xb184b19390539540b384405191704350974053103210a0525471507150212170) = box27658_9_gram25_run0 :=
  box27658_9_gram25_run0_eq

private def box27658_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram25_run0 0 0 0 7 (59726870810909) false).map Grid.toRows)
private def box27658_9_gram25_left : Option (Grid 12) := box27658_9_gram25_leftRows.map Grid.ofRows
private theorem box27658_9_gram25_left_eq : splitChild? row27658Orientation.signs box27658_9_gram25_run0 0 0 0 7 (59726870810909) false = box27658_9_gram25_left := by decide +kernel

private def box27658_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram25_run0 0 0 0 7 (59726870810909) true).map Grid.toRows)
private def box27658_9_gram25_right : Option (Grid 12) := box27658_9_gram25_rightRows.map Grid.ofRows
private theorem box27658_9_gram25_right_eq : splitChild? row27658Orientation.signs box27658_9_gram25_run0 0 0 0 7 (59726870810909) true = box27658_9_gram25_right := by decide +kernel

private def box27658_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram25_left.bind (run row27658Orientation.signs 32 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570847092708270a950a45073509740b540954085402130612053105210321063976097a0b4b0849073807376326132b2815071502132702170a450735097407310))).map Grid.toRows)
private def box27658_9_gram26_run0 : Option (Grid 12) := box27658_9_gram26_run0Rows.map Grid.ofRows
private theorem box27658_9_gram26_run0_eq : (box27658_9_gram25_left.bind (run row27658Orientation.signs 32 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570847092708270a950a45073509740b540954085402130612053105210321063976097a0b4b0849073807376326132b2815071502132702170a450735097407310)) = box27658_9_gram26_run0 := by decide +kernel

private def box27658_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram26_run0.bind (run row27658Orientation.signs 32 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570))).map Grid.toRows)
private def box27658_9_gram26_run32 : Option (Grid 12) := box27658_9_gram26_run32Rows.map Grid.ofRows
private theorem box27658_9_gram26_run32_eq : (box27658_9_gram26_run0.bind (run row27658Orientation.signs 32 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570)) = box27658_9_gram26_run32 := by decide +kernel

private def box27658_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram26_run32.bind (run row27658Orientation.signs 9 0xa075a065a0b4b0a4b08465a38073a763a753))).map Grid.toRows)
private def box27658_9_gram26_run64 : Option (Grid 12) := box27658_9_gram26_run64Rows.map Grid.ofRows
private theorem box27658_9_gram26_run64_eq : (box27658_9_gram26_run32.bind (run row27658Orientation.signs 9 0xa075a065a0b4b0a4b08465a38073a763a753)) = box27658_9_gram26_run64 := by decide +kernel

private theorem box27658_9_gram26_run : box27658_9_gram25_left.bind (run row27658Orientation.signs 73 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570847092708270a950a45073509740b540954085402130612053105210321063976097a0b4b0849073807376326132b2815071502132702170a450735097407310) = box27658_9_gram26_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570847092708270a950a45073509740b540954085402130612053105210321063976097a0b4b0849073807376326132b2815071502132702170a450735097407310 box27658_9_gram26_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570 box27658_9_gram26_run32_eq (box27658_9_gram26_run64_eq))

def box27658_9_gram26 : Tree 12 := .close 73 0xa075a065a0b4b0a4b08465a38073a763a753a453a352a052605276326532502184704370a450a350213073205310321065baa39763975287a296a0b4b584b08480739253763240518541b6215021b2908570847092708270a950a45073509740b540954085402130612053105210321063976097a0b4b0849073807376326132b2815071502132702170a450735097407310
private theorem box27658_9_gram26_checked : box27658_9_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram26_run (by decide +kernel)

private def box27658_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram25_right.bind (run row27658Orientation.signs 12 0xa95097409073974032109073807132702170a45097407310))).map Grid.toRows)
private def box27658_9_gram27_run0 : Option (Grid 12) := box27658_9_gram27_run0Rows.map Grid.ofRows
private theorem box27658_9_gram27_run0_eq : (box27658_9_gram25_right.bind (run row27658Orientation.signs 12 0xa95097409073974032109073807132702170a45097407310)) = box27658_9_gram27_run0 := by decide +kernel

private theorem box27658_9_gram27_run : box27658_9_gram25_right.bind (run row27658Orientation.signs 12 0xa95097409073974032109073807132702170a45097407310) = box27658_9_gram27_run0 :=
  box27658_9_gram27_run0_eq

private def box27658_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram27_run0 0 0 1 7 (-118999348877352) false).map Grid.toRows)
private def box27658_9_gram27_left : Option (Grid 12) := box27658_9_gram27_leftRows.map Grid.ofRows
private theorem box27658_9_gram27_left_eq : splitChild? row27658Orientation.signs box27658_9_gram27_run0 0 0 1 7 (-118999348877352) false = box27658_9_gram27_left := by decide +kernel

private def box27658_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram27_run0 0 0 1 7 (-118999348877352) true).map Grid.toRows)
private def box27658_9_gram27_right : Option (Grid 12) := box27658_9_gram27_rightRows.map Grid.ofRows
private theorem box27658_9_gram27_right_eq : splitChild? row27658Orientation.signs box27658_9_gram27_run0 0 0 1 7 (-118999348877352) true = box27658_9_gram27_right := by decide +kernel

private def box27658_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram27_left.bind (run row27658Orientation.signs 32 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270a450984097409540a296a0b4b0849073405198709270a950a450974095403210a0b4b384b0849073807354714371827152718071507142514051502121707310))).map Grid.toRows)
private def box27658_9_gram28_run0 : Option (Grid 12) := box27658_9_gram28_run0Rows.map Grid.ofRows
private theorem box27658_9_gram28_run0_eq : (box27658_9_gram27_left.bind (run row27658Orientation.signs 32 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270a450984097409540a296a0b4b0849073405198709270a950a450974095403210a0b4b384b0849073807354714371827152718071507142514051502121707310)) = box27658_9_gram28_run0 := by decide +kernel

private def box27658_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram28_run0.bind (run row27658Orientation.signs 32 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270))).map Grid.toRows)
private def box27658_9_gram28_run32 : Option (Grid 12) := box27658_9_gram28_run32Rows.map Grid.ofRows
private theorem box27658_9_gram28_run32_eq : (box27658_9_gram28_run0.bind (run row27658Orientation.signs 32 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270)) = box27658_9_gram28_run32 := by decide +kernel

private def box27658_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram28_run32.bind (run row27658Orientation.signs 11 0xa23132a8a387a796a2967695a175a8b465a3a753a453))).map Grid.toRows)
private def box27658_9_gram28_run64 : Option (Grid 12) := box27658_9_gram28_run64Rows.map Grid.ofRows
private theorem box27658_9_gram28_run64_eq : (box27658_9_gram28_run32.bind (run row27658Orientation.signs 11 0xa23132a8a387a796a2967695a175a8b465a3a753a453)) = box27658_9_gram28_run64 := by decide +kernel

private theorem box27658_9_gram28_run : box27658_9_gram27_left.bind (run row27658Orientation.signs 75 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270a450984097409540a296a0b4b0849073405198709270a950a450974095403210a0b4b384b0849073807354714371827152718071507142514051502121707310) = box27658_9_gram28_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270a450984097409540a296a0b4b0849073405198709270a950a450974095403210a0b4b384b0849073807354714371827152718071507142514051502121707310 box27658_9_gram28_run0_eq (run_from_eq row27658Orientation.signs 32 11 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270 box27658_9_gram28_run32_eq (box27658_9_gram28_run64_eq))

def box27658_9_gram28 : Tree 12 := .close 75 0xa23132a8a387a796a2967695a175a8b465a3a753a453a952a352a15276326532a821b4909270a45097409540a8b9a3b96397a296b0a5a0b4b0a4b384b084b59390737692a952a452a152a05253418470437092704270a450984097409540a296a0b4b0849073405198709270a950a450974095403210a0b4b384b0849073807354714371827152718071507142514051502121707310
private theorem box27658_9_gram28_checked : box27658_9_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram28_run (by decide +kernel)

private def box27658_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram27_right.bind (run row27658Orientation.signs 32 0x65a365939562a352635265325341a321a35043509540a12065ba6397a296a0b4b0847632b68140518621847092708270a950a4509740b540954081303210a397a0b4b08490738073613254715271507140715021327021707310))).map Grid.toRows)
private def box27658_9_gram29_run0 : Option (Grid 12) := box27658_9_gram29_run0Rows.map Grid.ofRows
private theorem box27658_9_gram29_run0_eq : (box27658_9_gram27_right.bind (run row27658Orientation.signs 32 0x65a365939562a352635265325341a321a35043509540a12065ba6397a296a0b4b0847632b68140518621847092708270a950a4509740b540954081303210a397a0b4b08490738073613254715271507140715021327021707310)) = box27658_9_gram29_run0 := by decide +kernel

private def box27658_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram29_run0.bind (run row27658Orientation.signs 13 0x65a365939562a352635265325341a321a35043509540a12065ba))).map Grid.toRows)
private def box27658_9_gram29_run32 : Option (Grid 12) := box27658_9_gram29_run32Rows.map Grid.ofRows
private theorem box27658_9_gram29_run32_eq : (box27658_9_gram29_run0.bind (run row27658Orientation.signs 13 0x65a365939562a352635265325341a321a35043509540a12065ba)) = box27658_9_gram29_run32 := by decide +kernel

private theorem box27658_9_gram29_run : box27658_9_gram27_right.bind (run row27658Orientation.signs 45 0x65a365939562a352635265325341a321a35043509540a12065ba6397a296a0b4b0847632b68140518621847092708270a950a4509740b540954081303210a397a0b4b08490738073613254715271507140715021327021707310) = box27658_9_gram29_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x65a365939562a352635265325341a321a35043509540a12065ba6397a296a0b4b0847632b68140518621847092708270a950a4509740b540954081303210a397a0b4b08490738073613254715271507140715021327021707310 box27658_9_gram29_run0_eq (box27658_9_gram29_run32_eq)

def box27658_9_gram29 : Tree 12 := .close 45 0x65a365939562a352635265325341a321a35043509540a12065ba6397a296a0b4b0847632b68140518621847092708270a950a4509740b540954081303210a397a0b4b08490738073613254715271507140715021327021707310
private theorem box27658_9_gram29_checked : box27658_9_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram29_run (by decide +kernel)

def box27658_9_gram27 : Tree 12 := .split 12 0xa95097409073974032109073807132702170a45097407310 1 7 (-118999348877352) box27658_9_gram28 box27658_9_gram29
private theorem box27658_9_gram27_checked : box27658_9_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram27_run box27658_9_gram27_left_eq box27658_9_gram27_right_eq box27658_9_gram28_checked box27658_9_gram29_checked

def box27658_9_gram25 : Tree 12 := .split 16 0xb184b19390539540b384405191704350974053103210a0525471507150212170 0 7 (59726870810909) box27658_9_gram26 box27658_9_gram27
private theorem box27658_9_gram25_checked : box27658_9_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram25_run box27658_9_gram25_left_eq box27658_9_gram25_right_eq box27658_9_gram26_checked box27658_9_gram27_checked

def box27658_9_gram17 : Tree 12 := .split 10 0x21303210507386532130b0839173807332707310 1 7 (-123126340382749) box27658_9_gram18 box27658_9_gram25
theorem box27658_9_gram17_checked : box27658_9_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram17_run box27658_9_gram17_left_eq box27658_9_gram17_right_eq box27658_9_gram18_checked box27658_9_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
