module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram228_right.bind (run row27658Orientation.signs 12 0x4350b083534140314350b384534140314350547143715071))).map Grid.toRows)
private def box27658_15_gram238_run0 : Option (Grid 12) := box27658_15_gram238_run0Rows.map Grid.ofRows
private theorem box27658_15_gram238_run0_eq : (box27658_15_gram228_right.bind (run row27658Orientation.signs 12 0x4350b083534140314350b384534140314350547143715071)) = box27658_15_gram238_run0 := by decide +kernel

private theorem box27658_15_gram238_run : box27658_15_gram228_right.bind (run row27658Orientation.signs 12 0x4350b083534140314350b384534140314350547143715071) = box27658_15_gram238_run0 :=
  box27658_15_gram238_run0_eq

private def box27658_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram238_run0 0 0 0 7 (118751127577176) false).map Grid.toRows)
private def box27658_15_gram238_left : Option (Grid 12) := box27658_15_gram238_leftRows.map Grid.ofRows
private theorem box27658_15_gram238_left_eq : splitChild? row27658Orientation.signs box27658_15_gram238_run0 0 0 0 7 (118751127577176) false = box27658_15_gram238_left := by decide +kernel

private def box27658_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram238_run0 0 0 0 7 (118751127577176) true).map Grid.toRows)
private def box27658_15_gram238_right : Option (Grid 12) := box27658_15_gram238_rightRows.map Grid.ofRows
private theorem box27658_15_gram238_right_eq : splitChild? row27658Orientation.signs box27658_15_gram238_run0 0 0 0 7 (118751127577176) true = box27658_15_gram238_right := by decide +kernel

private def box27658_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram238_left.bind (run row27658Orientation.signs 24 0xb1939740905395409053954091742174905353415041b290927042709740954090534071403142538672437132707310))).map Grid.toRows)
private def box27658_15_gram239_run0 : Option (Grid 12) := box27658_15_gram239_run0Rows.map Grid.ofRows
private theorem box27658_15_gram239_run0_eq : (box27658_15_gram238_left.bind (run row27658Orientation.signs 24 0xb1939740905395409053954091742174905353415041b290927042709740954090534071403142538672437132707310)) = box27658_15_gram239_run0 := by decide +kernel

private theorem box27658_15_gram239_run : box27658_15_gram238_left.bind (run row27658Orientation.signs 24 0xb1939740905395409053954091742174905353415041b290927042709740954090534071403142538672437132707310) = box27658_15_gram239_run0 :=
  box27658_15_gram239_run0_eq

private def box27658_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram239_run0 0 0 1 7 (-75840822351621) false).map Grid.toRows)
private def box27658_15_gram239_left : Option (Grid 12) := box27658_15_gram239_leftRows.map Grid.ofRows
private theorem box27658_15_gram239_left_eq : splitChild? row27658Orientation.signs box27658_15_gram239_run0 0 0 1 7 (-75840822351621) false = box27658_15_gram239_left := by decide +kernel

private def box27658_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram239_run0 0 0 1 7 (-75840822351621) true).map Grid.toRows)
private def box27658_15_gram239_right : Option (Grid 12) := box27658_15_gram239_rightRows.map Grid.ofRows
private theorem box27658_15_gram239_right_eq : splitChild? row27658Orientation.signs box27658_15_gram239_run0 0 0 1 7 (-75840822351621) true = box27658_15_gram239_right := by decide +kernel

private def box27658_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram239_left.bind (run row27658Orientation.signs 23 0xb1939174b593974095409053954021749053857185415341504142709540b384b184847154714371507140717310))).map Grid.toRows)
private def box27658_15_gram240_run0 : Option (Grid 12) := box27658_15_gram240_run0Rows.map Grid.ofRows
private theorem box27658_15_gram240_run0_eq : (box27658_15_gram239_left.bind (run row27658Orientation.signs 23 0xb1939174b593974095409053954021749053857185415341504142709540b384b184847154714371507140717310)) = box27658_15_gram240_run0 := by decide +kernel

private theorem box27658_15_gram240_run : box27658_15_gram239_left.bind (run row27658Orientation.signs 23 0xb1939174b593974095409053954021749053857185415341504142709540b384b184847154714371507140717310) = box27658_15_gram240_run0 :=
  box27658_15_gram240_run0_eq

private def box27658_15_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram240_run0 0 0 0 7 (116359307140916) false).map Grid.toRows)
private def box27658_15_gram240_left : Option (Grid 12) := box27658_15_gram240_leftRows.map Grid.ofRows
private theorem box27658_15_gram240_left_eq : splitChild? row27658Orientation.signs box27658_15_gram240_run0 0 0 0 7 (116359307140916) false = box27658_15_gram240_left := by decide +kernel

private def box27658_15_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram240_run0 0 0 0 7 (116359307140916) true).map Grid.toRows)
private def box27658_15_gram240_right : Option (Grid 12) := box27658_15_gram240_rightRows.map Grid.ofRows
private theorem box27658_15_gram240_right_eq : splitChild? row27658Orientation.signs box27658_15_gram240_run0 0 0 0 7 (116359307140916) true = box27658_15_gram240_right := by decide +kernel

private def box27658_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram240_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b0839253905365328471827150715341b621b32198709540914065bab296b695b2845074b5938273817380739253763265326132b28153714371827152714271407142703270217097407310))).map Grid.toRows)
private def box27658_15_gram241_run0 : Option (Grid 12) := box27658_15_gram241_run0Rows.map Grid.ofRows
private theorem box27658_15_gram241_run0_eq : (box27658_15_gram240_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b0839253905365328471827150715341b621b32198709540914065bab296b695b2845074b5938273817380739253763265326132b28153714371827152714271407142703270217097407310)) = box27658_15_gram241_run0 := by decide +kernel

private def box27658_15_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram241_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b08392539053653284718271))).map Grid.toRows)
private def box27658_15_gram241_run32 : Option (Grid 12) := box27658_15_gram241_run32Rows.map Grid.ofRows
private theorem box27658_15_gram241_run32_eq : (box27658_15_gram241_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b08392539053653284718271)) = box27658_15_gram241_run32 := by decide +kernel

private def box27658_15_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram241_run32.bind (run row27658Orientation.signs 3 0xb186b176b6a5))).map Grid.toRows)
private def box27658_15_gram241_run64 : Option (Grid 12) := box27658_15_gram241_run64Rows.map Grid.ofRows
private theorem box27658_15_gram241_run64_eq : (box27658_15_gram241_run32.bind (run row27658Orientation.signs 3 0xb186b176b6a5)) = box27658_15_gram241_run64 := by decide +kernel

private theorem box27658_15_gram241_run : box27658_15_gram240_left.bind (run row27658Orientation.signs 67 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b0839253905365328471827150715341b621b32198709540914065bab296b695b2845074b5938273817380739253763265326132b28153714371827152714271407142703270217097407310) = box27658_15_gram241_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b0839253905365328471827150715341b621b32198709540914065bab296b695b2845074b5938273817380739253763265326132b28153714371827152714271407142703270217097407310 box27658_15_gram241_run0_eq (run_from_eq row27658Orientation.signs 32 3 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b08392539053653284718271 box27658_15_gram241_run32_eq (box27658_15_gram241_run64_eq))

def box27658_15_gram241 : Tree 12 := .close 67 0xb186b176b6a5617586b4b5936493b193b6838673645395626352b781b7218621b321b490954065ba86b9b296b6a5b284b184b0849174b593b193b0839253905365328471827150715341b621b32198709540914065bab296b695b2845074b5938273817380739253763265326132b28153714371827152714271407142703270217097407310
private theorem box27658_15_gram241_checked : box27658_15_gram241.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram240_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram241_run (by decide +kernel)

private def box27658_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram240_right.bind (run row27658Orientation.signs 32 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041b621b49098704270954065ba6197b296b695b384b08491745074b083807392539053763265326132b28143718271527142718071507140713270217097407310))).map Grid.toRows)
private def box27658_15_gram242_run0 : Option (Grid 12) := box27658_15_gram242_run0Rows.map Grid.ofRows
private theorem box27658_15_gram242_run0_eq : (box27658_15_gram240_right.bind (run row27658Orientation.signs 32 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041b621b49098704270954065ba6197b296b695b384b08491745074b083807392539053763265326132b28143718271527142718071507140713270217097407310)) = box27658_15_gram242_run0 := by decide +kernel

private def box27658_15_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram242_run0.bind (run row27658Orientation.signs 32 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041))).map Grid.toRows)
private def box27658_15_gram242_run32 : Option (Grid 12) := box27658_15_gram242_run32Rows.map Grid.ofRows
private theorem box27658_15_gram242_run32_eq : (box27658_15_gram242_run0.bind (run row27658Orientation.signs 32 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041)) = box27658_15_gram242_run32 := by decide +kernel

private def box27658_15_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram242_run32.bind (run row27658Orientation.signs 12 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b352))).map Grid.toRows)
private def box27658_15_gram242_run64 : Option (Grid 12) := box27658_15_gram242_run64Rows.map Grid.ofRows
private theorem box27658_15_gram242_run64_eq : (box27658_15_gram242_run32.bind (run row27658Orientation.signs 12 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b352)) = box27658_15_gram242_run64 := by decide +kernel

private theorem box27658_15_gram242_run : box27658_15_gram240_right.bind (run row27658Orientation.signs 76 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041b621b49098704270954065ba6197b296b695b384b08491745074b083807392539053763265326132b28143718271527142718071507140713270217097407310) = box27658_15_gram242_run64 :=
  run_from_eq row27658Orientation.signs 32 44 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041b621b49098704270954065ba6197b296b695b384b08491745074b083807392539053763265326132b28143718271527142718071507140713270217097407310 box27658_15_gram242_run0_eq (run_from_eq row27658Orientation.signs 32 12 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041 box27658_15_gram242_run32_eq (box27658_15_gram242_run64_eq))

def box27658_15_gram242 : Tree 12 := .close 76 0xb18686b5b6a5b1a56175a165b593b193b683a1b2b5a2b3526352615286b18621954065ba86b9b5a6b296b6a5a26592659174b59390536152b621b3219740954065bab296b6a5b284b593b193925390536152653253415041b621b49098704270954065ba6197b296b695b384b08491745074b083807392539053763265326132b28143718271527142718071507140713270217097407310
private theorem box27658_15_gram242_checked : box27658_15_gram242.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram240_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram242_run (by decide +kernel)

def box27658_15_gram240 : Tree 12 := .split 23 0xb1939174b593974095409053954021749053857185415341504142709540b384b184847154714371507140717310 0 7 (116359307140916) box27658_15_gram241 box27658_15_gram242
private theorem box27658_15_gram240_checked : box27658_15_gram240.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram239_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram240_run box27658_15_gram240_left_eq box27658_15_gram240_right_eq box27658_15_gram241_checked box27658_15_gram242_checked

private def box27658_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram239_right.bind (run row27658Orientation.signs 32 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b38491745074817392539053b643647276326132b28154715371437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_15_gram243_run0 : Option (Grid 12) := box27658_15_gram243_run0Rows.map Grid.ofRows
private theorem box27658_15_gram243_run0_eq : (box27658_15_gram239_right.bind (run row27658Orientation.signs 32 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b38491745074817392539053b643647276326132b28154715371437182715271427150714071327021707310)) = box27658_15_gram243_run0 := by decide +kernel

private def box27658_15_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram243_run0.bind (run row27658Orientation.signs 32 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b68386739253905384718271))).map Grid.toRows)
private def box27658_15_gram243_run32 : Option (Grid 12) := box27658_15_gram243_run32Rows.map Grid.ofRows
private theorem box27658_15_gram243_run32_eq : (box27658_15_gram243_run0.bind (run row27658Orientation.signs 32 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b68386739253905384718271)) = box27658_15_gram243_run32 := by decide +kernel

private def box27658_15_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram243_run32.bind (run row27658Orientation.signs 17 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621))).map Grid.toRows)
private def box27658_15_gram243_run64 : Option (Grid 12) := box27658_15_gram243_run64Rows.map Grid.ofRows
private theorem box27658_15_gram243_run64_eq : (box27658_15_gram243_run32.bind (run row27658Orientation.signs 17 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621)) = box27658_15_gram243_run64 := by decide +kernel

private theorem box27658_15_gram243_run : box27658_15_gram239_right.bind (run row27658Orientation.signs 81 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b38491745074817392539053b643647276326132b28154715371437182715271427150714071327021707310) = box27658_15_gram243_run64 :=
  run_from_eq row27658Orientation.signs 32 49 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b38491745074817392539053b643647276326132b28154715371437182715271427150714071327021707310 box27658_15_gram243_run0_eq (run_from_eq row27658Orientation.signs 32 17 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b68386739253905384718271 box27658_15_gram243_run32_eq (box27658_15_gram243_run64_eq))

def box27658_15_gram243 : Tree 12 := .close 81 0x61a56175a165a1b2b182763282b1b28165ba63b9b296b6a5a2659265b593b193b621b32192709740954065ba65976197b2969175b593b19392539053b2815341b621b3214350974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b38491745074817392539053b643647276326132b28154715371437182715271427150714071327021707310
private theorem box27658_15_gram243_checked : box27658_15_gram243.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram239_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram243_run (by decide +kernel)

def box27658_15_gram239 : Tree 12 := .split 24 0xb1939740905395409053954091742174905353415041b290927042709740954090534071403142538672437132707310 1 7 (-75840822351621) box27658_15_gram240 box27658_15_gram243
private theorem box27658_15_gram239_checked : box27658_15_gram239.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram238_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram239_run box27658_15_gram239_left_eq box27658_15_gram239_right_eq box27658_15_gram240_checked box27658_15_gram243_checked

private def box27658_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram238_right.bind (run row27658Orientation.signs 14 0xb193b7409174b08340319740b3849053867276324371507132707310))).map Grid.toRows)
private def box27658_15_gram244_run0 : Option (Grid 12) := box27658_15_gram244_run0Rows.map Grid.ofRows
private theorem box27658_15_gram244_run0_eq : (box27658_15_gram238_right.bind (run row27658Orientation.signs 14 0xb193b7409174b08340319740b3849053867276324371507132707310)) = box27658_15_gram244_run0 := by decide +kernel

private theorem box27658_15_gram244_run : box27658_15_gram238_right.bind (run row27658Orientation.signs 14 0xb193b7409174b08340319740b3849053867276324371507132707310) = box27658_15_gram244_run0 :=
  box27658_15_gram244_run0_eq

private def box27658_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram244_run0 0 0 1 7 (-75840822351621) false).map Grid.toRows)
private def box27658_15_gram244_left : Option (Grid 12) := box27658_15_gram244_leftRows.map Grid.ofRows
private theorem box27658_15_gram244_left_eq : splitChild? row27658Orientation.signs box27658_15_gram244_run0 0 0 1 7 (-75840822351621) false = box27658_15_gram244_left := by decide +kernel

private def box27658_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram244_run0 0 0 1 7 (-75840822351621) true).map Grid.toRows)
private def box27658_15_gram244_right : Option (Grid 12) := box27658_15_gram244_rightRows.map Grid.ofRows
private theorem box27658_15_gram244_right_eq : splitChild? row27658Orientation.signs box27658_15_gram244_run0 0 0 1 7 (-75840822351621) true = box27658_15_gram244_right := by decide +kernel

private def box27658_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram244_left.bind (run row27658Orientation.signs 20 0x65bab695a395b593905395409053503195409053b78153414031b384b18484715471437150717310))).map Grid.toRows)
private def box27658_15_gram245_run0 : Option (Grid 12) := box27658_15_gram245_run0Rows.map Grid.ofRows
private theorem box27658_15_gram245_run0_eq : (box27658_15_gram244_left.bind (run row27658Orientation.signs 20 0x65bab695a395b593905395409053503195409053b78153414031b384b18484715471437150717310)) = box27658_15_gram245_run0 := by decide +kernel

private theorem box27658_15_gram245_run : box27658_15_gram244_left.bind (run row27658Orientation.signs 20 0x65bab695a395b593905395409053503195409053b78153414031b384b18484715471437150717310) = box27658_15_gram245_run0 :=
  box27658_15_gram245_run0_eq

private def box27658_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram245_run0 0 0 0 7 (121142948013436) false).map Grid.toRows)
private def box27658_15_gram245_left : Option (Grid 12) := box27658_15_gram245_leftRows.map Grid.ofRows
private theorem box27658_15_gram245_left_eq : splitChild? row27658Orientation.signs box27658_15_gram245_run0 0 0 0 7 (121142948013436) false = box27658_15_gram245_left := by decide +kernel

private def box27658_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram245_run0 0 0 0 7 (121142948013436) true).map Grid.toRows)
private def box27658_15_gram245_right : Option (Grid 12) := box27658_15_gram245_rightRows.map Grid.ofRows
private theorem box27658_15_gram245_right_eq : splitChild? row27658Orientation.signs box27658_15_gram245_run0 0 0 0 7 (121142948013436) true = box27658_15_gram245_right := by decide +kernel

private def box27658_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram245_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab69561759174b593b19390539740954065bab69591742174b593905365325031427097409540527390535341423140319540b3846173217376324371407132707310))).map Grid.toRows)
private def box27658_15_gram246_run0 : Option (Grid 12) := box27658_15_gram246_run0Rows.map Grid.ofRows
private theorem box27658_15_gram246_run0_eq : (box27658_15_gram245_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab69561759174b593b19390539740954065bab69591742174b593905365325031427097409540527390535341423140319540b3846173217376324371407132707310)) = box27658_15_gram246_run0 := by decide +kernel

private def box27658_15_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram246_run0.bind (run row27658Orientation.signs 32 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab695))).map Grid.toRows)
private def box27658_15_gram246_run32 : Option (Grid 12) := box27658_15_gram246_run32Rows.map Grid.ofRows
private theorem box27658_15_gram246_run32_eq : (box27658_15_gram246_run0.bind (run row27658Orientation.signs 32 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab695)) = box27658_15_gram246_run32 := by decide +kernel

private def box27658_15_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram246_run32.bind (run row27658Orientation.signs 2 0x65bab5a6))).map Grid.toRows)
private def box27658_15_gram246_run64 : Option (Grid 12) := box27658_15_gram246_run64Rows.map Grid.ofRows
private theorem box27658_15_gram246_run64_eq : (box27658_15_gram246_run32.bind (run row27658Orientation.signs 2 0x65bab5a6)) = box27658_15_gram246_run64 := by decide +kernel

private theorem box27658_15_gram246_run : box27658_15_gram245_left.bind (run row27658Orientation.signs 66 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab69561759174b593b19390539740954065bab69591742174b593905365325031427097409540527390535341423140319540b3846173217376324371407132707310) = box27658_15_gram246_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab69561759174b593b19390539740954065bab69591742174b593905365325031427097409540527390535341423140319540b3846173217376324371407132707310 box27658_15_gram246_run0_eq (run_from_eq row27658Orientation.signs 32 2 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab695 box27658_15_gram246_run32_eq (box27658_15_gram246_run64_eq))

private def box27658_15_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram246_run64 0 0 1 7 (-77694379430242) false).map Grid.toRows)
private def box27658_15_gram246_left : Option (Grid 12) := box27658_15_gram246_leftRows.map Grid.ofRows
private theorem box27658_15_gram246_left_eq : splitChild? row27658Orientation.signs box27658_15_gram246_run64 0 0 1 7 (-77694379430242) false = box27658_15_gram246_left := by decide +kernel

private def box27658_15_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram246_run64 0 0 1 7 (-77694379430242) true).map Grid.toRows)
private def box27658_15_gram246_right : Option (Grid 12) := box27658_15_gram246_rightRows.map Grid.ofRows
private theorem box27658_15_gram246_right_eq : splitChild? row27658Orientation.signs box27658_15_gram246_run64 0 0 1 7 (-77694379430242) true = box27658_15_gram246_right := by decide +kernel

private def box27658_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram246_left.bind (run row27658Orientation.signs 23 0x765165ba61b881b6b1a6b6a56175a165b193b6838673657376539143635276326132867143715271327021707310))).map Grid.toRows)
private def box27658_15_gram247_run0 : Option (Grid 12) := box27658_15_gram247_run0Rows.map Grid.ofRows
private theorem box27658_15_gram247_run0_eq : (box27658_15_gram246_left.bind (run row27658Orientation.signs 23 0x765165ba61b881b6b1a6b6a56175a165b193b6838673657376539143635276326132867143715271327021707310)) = box27658_15_gram247_run0 := by decide +kernel

private theorem box27658_15_gram247_run : box27658_15_gram246_left.bind (run row27658Orientation.signs 23 0x765165ba61b881b6b1a6b6a56175a165b193b6838673657376539143635276326132867143715271327021707310) = box27658_15_gram247_run0 :=
  box27658_15_gram247_run0_eq

def box27658_15_gram247 : Tree 12 := .close 23 0x765165ba61b881b6b1a6b6a56175a165b193b6838673657376539143635276326132867143715271327021707310
private theorem box27658_15_gram247_checked : box27658_15_gram247.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram246_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram247_run (by decide +kernel)

private def box27658_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram246_right.bind (run row27658Orientation.signs 22 0x20755273526350636072635276515341504165ba63b9b6a56175b38476326132b67143714071327021707310))).map Grid.toRows)
private def box27658_15_gram248_run0 : Option (Grid 12) := box27658_15_gram248_run0Rows.map Grid.ofRows
private theorem box27658_15_gram248_run0_eq : (box27658_15_gram246_right.bind (run row27658Orientation.signs 22 0x20755273526350636072635276515341504165ba63b9b6a56175b38476326132b67143714071327021707310)) = box27658_15_gram248_run0 := by decide +kernel

private theorem box27658_15_gram248_run : box27658_15_gram246_right.bind (run row27658Orientation.signs 22 0x20755273526350636072635276515341504165ba63b9b6a56175b38476326132b67143714071327021707310) = box27658_15_gram248_run0 :=
  box27658_15_gram248_run0_eq

def box27658_15_gram248 : Tree 12 := .close 22 0x20755273526350636072635276515341504165ba63b9b6a56175b38476326132b67143714071327021707310
private theorem box27658_15_gram248_checked : box27658_15_gram248.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram246_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram248_run (by decide +kernel)

def box27658_15_gram246 : Tree 12 := .split 66 0x65bab5a6b6a56175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b67165ba6175b193b67165ba61759174b593b193b6719740954065bab69561759174b593b19390539740954065bab69591742174b593905365325031427097409540527390535341423140319540b3846173217376324371407132707310 1 7 (-77694379430242) box27658_15_gram247 box27658_15_gram248
private theorem box27658_15_gram246_checked : box27658_15_gram246.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram245_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram246_run box27658_15_gram246_left_eq box27658_15_gram246_right_eq box27658_15_gram247_checked box27658_15_gram248_checked

private def box27658_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram245_right.bind (run row27658Orientation.signs 32 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593b193657352739253a35263525341a321b5908270954065bab695a265a165b384b084917465735273617321738073a15276324371507140713270217097407310))).map Grid.toRows)
private def box27658_15_gram249_run0 : Option (Grid 12) := box27658_15_gram249_run0Rows.map Grid.ofRows
private theorem box27658_15_gram249_run0_eq : (box27658_15_gram245_right.bind (run row27658Orientation.signs 32 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593b193657352739253a35263525341a321b5908270954065bab695a265a165b384b084917465735273617321738073a15276324371507140713270217097407310)) = box27658_15_gram249_run0 := by decide +kernel

private def box27658_15_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram249_run0.bind (run row27658Orientation.signs 16 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593))).map Grid.toRows)
private def box27658_15_gram249_run32 : Option (Grid 12) := box27658_15_gram249_run32Rows.map Grid.ofRows
private theorem box27658_15_gram249_run32_eq : (box27658_15_gram249_run0.bind (run row27658Orientation.signs 16 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593)) = box27658_15_gram249_run32 := by decide +kernel

private theorem box27658_15_gram249_run : box27658_15_gram245_right.bind (run row27658Orientation.signs 48 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593b193657352739253a35263525341a321b5908270954065bab695a265a165b384b084917465735273617321738073a15276324371507140713270217097407310) = box27658_15_gram249_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593b193657352739253a35263525341a321b5908270954065bab695a265a165b384b084917465735273617321738073a15276324371507140713270217097407310 box27658_15_gram249_run0_eq (box27658_15_gram249_run32_eq)

def box27658_15_gram249 : Tree 12 := .close 48 0xa263a253a3b26352b28165ba63b9b296b176b6a5b6956175a365a2659265b593b193657352739253a35263525341a321b5908270954065bab695a265a165b384b084917465735273617321738073a15276324371507140713270217097407310
private theorem box27658_15_gram249_checked : box27658_15_gram249.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram245_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram249_run (by decide +kernel)

def box27658_15_gram245 : Tree 12 := .split 20 0x65bab695a395b593905395409053503195409053b78153414031b384b18484715471437150717310 0 7 (121142948013436) box27658_15_gram246 box27658_15_gram249
private theorem box27658_15_gram245_checked : box27658_15_gram245.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram244_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram245_run box27658_15_gram245_left_eq box27658_15_gram245_right_eq box27658_15_gram246_checked box27658_15_gram249_checked

private def box27658_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram244_right.bind (run row27658Orientation.signs 19 0xb5939053954091749053974095409053b781534140319540b384b18484715471437150717310))).map Grid.toRows)
private def box27658_15_gram250_run0 : Option (Grid 12) := box27658_15_gram250_run0Rows.map Grid.ofRows
private theorem box27658_15_gram250_run0_eq : (box27658_15_gram244_right.bind (run row27658Orientation.signs 19 0xb5939053954091749053974095409053b781534140319540b384b18484715471437150717310)) = box27658_15_gram250_run0 := by decide +kernel

private theorem box27658_15_gram250_run : box27658_15_gram244_right.bind (run row27658Orientation.signs 19 0xb5939053954091749053974095409053b781534140319540b384b18484715471437150717310) = box27658_15_gram250_run0 :=
  box27658_15_gram250_run0_eq

private def box27658_15_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram250_run0 0 0 0 7 (121142948013436) false).map Grid.toRows)
private def box27658_15_gram250_left : Option (Grid 12) := box27658_15_gram250_leftRows.map Grid.ofRows
private theorem box27658_15_gram250_left_eq : splitChild? row27658Orientation.signs box27658_15_gram250_run0 0 0 0 7 (121142948013436) false = box27658_15_gram250_left := by decide +kernel

private def box27658_15_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram250_run0 0 0 0 7 (121142948013436) true).map Grid.toRows)
private def box27658_15_gram250_right : Option (Grid 12) := box27658_15_gram250_rightRows.map Grid.ofRows
private theorem box27658_15_gram250_right_eq : splitChild? row27658Orientation.signs box27658_15_gram250_run0 0 0 0 7 (121142948013436) true = box27658_15_gram250_right := by decide +kernel

private def box27658_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram250_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b08392539053863265326132847182715271507153418621b32198702170974095409140213065bab29691745074b193b283b6738273817361738073925376324371407192703270917097407310))).map Grid.toRows)
private def box27658_15_gram251_run0 : Option (Grid 12) := box27658_15_gram251_run0Rows.map Grid.ofRows
private theorem box27658_15_gram251_run0_eq : (box27658_15_gram250_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b08392539053863265326132847182715271507153418621b32198702170974095409140213065bab29691745074b193b283b6738273817361738073925376324371407192703270917097407310)) = box27658_15_gram251_run0 := by decide +kernel

private def box27658_15_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram251_run0.bind (run row27658Orientation.signs 31 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b083925390538632653261328471))).map Grid.toRows)
private def box27658_15_gram251_run32 : Option (Grid 12) := box27658_15_gram251_run32Rows.map Grid.ofRows
private theorem box27658_15_gram251_run32_eq : (box27658_15_gram251_run0.bind (run row27658Orientation.signs 31 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b083925390538632653261328471)) = box27658_15_gram251_run32 := by decide +kernel

private theorem box27658_15_gram251_run : box27658_15_gram250_left.bind (run row27658Orientation.signs 63 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b08392539053863265326132847182715271507153418621b32198702170974095409140213065bab29691745074b193b283b6738273817361738073925376324371407192703270917097407310) = box27658_15_gram251_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b08392539053863265326132847182715271507153418621b32198702170974095409140213065bab29691745074b193b283b6738273817361738073925376324371407192703270917097407310 box27658_15_gram251_run0_eq (box27658_15_gram251_run32_eq)

def box27658_15_gram251 : Tree 12 := .close 63 0x81b6b186b176b6a5617586b4b593b683867364536352b321b490b740954065ba86b96497b296b6a5b695b084b593b193b08392539053863265326132847182715271507153418621b32198702170974095409140213065bab29691745074b193b283b6738273817361738073925376324371407192703270917097407310
private theorem box27658_15_gram251_checked : box27658_15_gram251.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram250_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram251_run (by decide +kernel)

private def box27658_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram250_right.bind (run row27658Orientation.signs 32 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b28150419270427097409540b296b695b593b19352739253905365324071534150414231403182709540b38461732173905376324371827180715071327021707310))).map Grid.toRows)
private def box27658_15_gram252_run0 : Option (Grid 12) := box27658_15_gram252_run0Rows.map Grid.ofRows
private theorem box27658_15_gram252_run0_eq : (box27658_15_gram250_right.bind (run row27658Orientation.signs 32 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b28150419270427097409540b296b695b593b19352739253905365324071534150414231403182709540b38461732173905376324371827180715071327021707310)) = box27658_15_gram252_run0 := by decide +kernel

private def box27658_15_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram252_run0.bind (run row27658Orientation.signs 32 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b281))).map Grid.toRows)
private def box27658_15_gram252_run32 : Option (Grid 12) := box27658_15_gram252_run32Rows.map Grid.ofRows
private theorem box27658_15_gram252_run32_eq : (box27658_15_gram252_run0.bind (run row27658Orientation.signs 32 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b281)) = box27658_15_gram252_run32 := by decide +kernel

private def box27658_15_gram252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram252_run32.bind (run row27658Orientation.signs 31 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a5769563956175))).map Grid.toRows)
private def box27658_15_gram252_run64 : Option (Grid 12) := box27658_15_gram252_run64Rows.map Grid.ofRows
private theorem box27658_15_gram252_run64_eq : (box27658_15_gram252_run32.bind (run row27658Orientation.signs 31 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a5769563956175)) = box27658_15_gram252_run64 := by decide +kernel

private theorem box27658_15_gram252_run : box27658_15_gram250_right.bind (run row27658Orientation.signs 95 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b28150419270427097409540b296b695b593b19352739253905365324071534150414231403182709540b38461732173905376324371827180715071327021707310) = box27658_15_gram252_run64 :=
  run_from_eq row27658Orientation.signs 32 63 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b28150419270427097409540b296b695b593b19352739253905365324071534150414231403182709540b38461732173905376324371827180715071327021707310 box27658_15_gram252_run0_eq (run_from_eq row27658Orientation.signs 32 31 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b281 box27658_15_gram252_run32_eq (box27658_15_gram252_run64_eq))

def box27658_15_gram252 : Tree 12 := .close 95 0x21b8b18781b6b1a6b796b296b6a57695617597659265a165b593b193b683b352635276326532613286b1b671867165bab5a6b2965296b6a576956395617597659265b67165ba6175b67165ba6175b593b193b671954065bab69561759174b593b1939053653261329740954065bab695527491742174b59390536532b28150419270427097409540b296b695b593b19352739253905365324071534150414231403182709540b38461732173905376324371827180715071327021707310
private theorem box27658_15_gram252_checked : box27658_15_gram252.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram250_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram252_run (by decide +kernel)

def box27658_15_gram250 : Tree 12 := .split 19 0xb5939053954091749053974095409053b781534140319540b384b18484715471437150717310 0 7 (121142948013436) box27658_15_gram251 box27658_15_gram252
private theorem box27658_15_gram250_checked : box27658_15_gram250.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram244_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram250_run box27658_15_gram250_left_eq box27658_15_gram250_right_eq box27658_15_gram251_checked box27658_15_gram252_checked

def box27658_15_gram244 : Tree 12 := .split 14 0xb193b7409174b08340319740b3849053867276324371507132707310 1 7 (-75840822351621) box27658_15_gram245 box27658_15_gram250
private theorem box27658_15_gram244_checked : box27658_15_gram244.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram238_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram244_run box27658_15_gram244_left_eq box27658_15_gram244_right_eq box27658_15_gram245_checked box27658_15_gram250_checked

def box27658_15_gram238 : Tree 12 := .split 12 0x4350b083534140314350b384534140314350547143715071 0 7 (118751127577176) box27658_15_gram239 box27658_15_gram244
theorem box27658_15_gram238_checked : box27658_15_gram238.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram228_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram238_run box27658_15_gram238_left_eq box27658_15_gram238_right_eq box27658_15_gram239_checked box27658_15_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
