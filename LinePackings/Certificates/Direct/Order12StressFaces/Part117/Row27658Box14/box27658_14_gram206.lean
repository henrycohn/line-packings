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
private def box27658_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram196_right.bind (run row27658Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27658_14_gram206_run0 : Option (Grid 12) := box27658_14_gram206_run0Rows.map Grid.ofRows
private theorem box27658_14_gram206_run0_eq : (box27658_14_gram196_right.bind (run row27658Orientation.signs 2 0x54715071)) = box27658_14_gram206_run0 := by decide +kernel

private theorem box27658_14_gram206_run : box27658_14_gram196_right.bind (run row27658Orientation.signs 2 0x54715071) = box27658_14_gram206_run0 :=
  box27658_14_gram206_run0_eq

private def box27658_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram206_run0 0 0 0 7 (118894653613086) false).map Grid.toRows)
private def box27658_14_gram206_left : Option (Grid 12) := box27658_14_gram206_leftRows.map Grid.ofRows
private theorem box27658_14_gram206_left_eq : splitChild? row27658Orientation.signs box27658_14_gram206_run0 0 0 0 7 (118894653613086) false = box27658_14_gram206_left := by decide +kernel

private def box27658_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram206_run0 0 0 0 7 (118894653613086) true).map Grid.toRows)
private def box27658_14_gram206_right : Option (Grid 12) := box27658_14_gram206_rightRows.map Grid.ofRows
private theorem box27658_14_gram206_right_eq : splitChild? row27658Orientation.signs box27658_14_gram206_run0 0 0 0 7 (118894653613086) true = box27658_14_gram206_right := by decide +kernel

private def box27658_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram206_left.bind (run row27658Orientation.signs 21 0xb19397409053b290927095409174b083905397409540b384407153414031213042538672437132707310))).map Grid.toRows)
private def box27658_14_gram207_run0 : Option (Grid 12) := box27658_14_gram207_run0Rows.map Grid.ofRows
private theorem box27658_14_gram207_run0_eq : (box27658_14_gram206_left.bind (run row27658Orientation.signs 21 0xb19397409053b290927095409174b083905397409540b384407153414031213042538672437132707310)) = box27658_14_gram207_run0 := by decide +kernel

private theorem box27658_14_gram207_run : box27658_14_gram206_left.bind (run row27658Orientation.signs 21 0xb19397409053b290927095409174b083905397409540b384407153414031213042538672437132707310) = box27658_14_gram207_run0 :=
  box27658_14_gram207_run0_eq

private def box27658_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram207_run0 0 0 1 7 (-75696514588139) false).map Grid.toRows)
private def box27658_14_gram207_left : Option (Grid 12) := box27658_14_gram207_leftRows.map Grid.ofRows
private theorem box27658_14_gram207_left_eq : splitChild? row27658Orientation.signs box27658_14_gram207_run0 0 0 1 7 (-75696514588139) false = box27658_14_gram207_left := by decide +kernel

private def box27658_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram207_run0 0 0 1 7 (-75696514588139) true).map Grid.toRows)
private def box27658_14_gram207_right : Option (Grid 12) := box27658_14_gram207_rightRows.map Grid.ofRows
private theorem box27658_14_gram207_right_eq : splitChild? row27658Orientation.signs box27658_14_gram207_run0 0 0 1 7 (-75696514588139) true = box27658_14_gram207_right := by decide +kernel

private def box27658_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram207_left.bind (run row27658Orientation.signs 32 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540b28490536132b781b2818271527142712170b7409540b6952174b593b1939053534142709540b384b18491745074763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_14_gram208_run0 : Option (Grid 12) := box27658_14_gram208_run0Rows.map Grid.ofRows
private theorem box27658_14_gram208_run0_eq : (box27658_14_gram207_left.bind (run row27658Orientation.signs 32 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540b28490536132b781b2818271527142712170b7409540b6952174b593b1939053534142709540b384b18491745074763284715471437180715071407132707310)) = box27658_14_gram208_run0 := by decide +kernel

private def box27658_14_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram208_run0.bind (run row27658Orientation.signs 18 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540))).map Grid.toRows)
private def box27658_14_gram208_run32 : Option (Grid 12) := box27658_14_gram208_run32Rows.map Grid.ofRows
private theorem box27658_14_gram208_run32_eq : (box27658_14_gram208_run0.bind (run row27658Orientation.signs 18 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540)) = box27658_14_gram208_run32 := by decide +kernel

private theorem box27658_14_gram208_run : box27658_14_gram207_left.bind (run row27658Orientation.signs 50 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540b28490536132b781b2818271527142712170b7409540b6952174b593b1939053534142709540b384b18491745074763284715471437180715071407132707310) = box27658_14_gram208_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540b28490536132b781b2818271527142712170b7409540b6952174b593b1939053534142709540b384b18491745074763284715471437180715071407132707310 box27658_14_gram208_run0_eq (box27658_14_gram208_run32_eq)

private def box27658_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram208_run32 0 0 0 7 (116392744772820) false).map Grid.toRows)
private def box27658_14_gram208_left : Option (Grid 12) := box27658_14_gram208_leftRows.map Grid.ofRows
private theorem box27658_14_gram208_left_eq : splitChild? row27658Orientation.signs box27658_14_gram208_run32 0 0 0 7 (116392744772820) false = box27658_14_gram208_left := by decide +kernel

private def box27658_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram208_run32 0 0 0 7 (116392744772820) true).map Grid.toRows)
private def box27658_14_gram208_right : Option (Grid 12) := box27658_14_gram208_rightRows.map Grid.ofRows
private theorem box27658_14_gram208_right_eq : splitChild? row27658Orientation.signs box27658_14_gram208_run32 0 0 0 7 (116392744772820) true = box27658_14_gram208_right := by decide +kernel

private def box27658_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram208_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b593b6838673925363526532b2815341b3218270954065bab5a6b2965074b593b193b683867381738073925386327632653253714371527140718621b321327021707310))).map Grid.toRows)
private def box27658_14_gram209_run0 : Option (Grid 12) := box27658_14_gram209_run0Rows.map Grid.ofRows
private theorem box27658_14_gram209_run0_eq : (box27658_14_gram208_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b593b6838673925363526532b2815341b3218270954065bab5a6b2965074b593b193b683867381738073925386327632653253714371527140718621b321327021707310)) = box27658_14_gram209_run0 := by decide +kernel

private def box27658_14_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram209_run0.bind (run row27658Orientation.signs 5 0xb296b6a59265b593b683))).map Grid.toRows)
private def box27658_14_gram209_run32 : Option (Grid 12) := box27658_14_gram209_run32Rows.map Grid.ofRows
private theorem box27658_14_gram209_run32_eq : (box27658_14_gram209_run0.bind (run row27658Orientation.signs 5 0xb296b6a59265b593b683)) = box27658_14_gram209_run32 := by decide +kernel

private theorem box27658_14_gram209_run : box27658_14_gram208_left.bind (run row27658Orientation.signs 37 0xb296b6a59265b593b6838673925363526532b2815341b3218270954065bab5a6b2965074b593b193b683867381738073925386327632653253714371527140718621b321327021707310) = box27658_14_gram209_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb296b6a59265b593b6838673925363526532b2815341b3218270954065bab5a6b2965074b593b193b683867381738073925386327632653253714371527140718621b321327021707310 box27658_14_gram209_run0_eq (box27658_14_gram209_run32_eq)

def box27658_14_gram209 : Tree 12 := .close 37 0xb296b6a59265b593b6838673925363526532b2815341b3218270954065bab5a6b2965074b593b193b683867381738073925386327632653253714371527140718621b321327021707310
private theorem box27658_14_gram209_checked : box27658_14_gram209.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram208_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram209_run (by decide +kernel)

private def box27658_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram208_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b32198709740b540954065bab296b6a5b284b0845074b593b193b08380739253905361527632653261324371827152714271807150714071b621b3214270327021707310))).map Grid.toRows)
private def box27658_14_gram210_run0 : Option (Grid 12) := box27658_14_gram210_run0Rows.map Grid.ofRows
private theorem box27658_14_gram210_run0_eq : (box27658_14_gram208_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b32198709740b540954065bab296b6a5b284b0845074b593b193b08380739253905361527632653261324371827152714271807150714071b621b3214270327021707310)) = box27658_14_gram210_run0 := by decide +kernel

private def box27658_14_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram210_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b3219870))).map Grid.toRows)
private def box27658_14_gram210_run32 : Option (Grid 12) := box27658_14_gram210_run32Rows.map Grid.ofRows
private theorem box27658_14_gram210_run32_eq : (box27658_14_gram210_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b3219870)) = box27658_14_gram210_run32 := by decide +kernel

private theorem box27658_14_gram210_run : box27658_14_gram208_right.bind (run row27658Orientation.signs 64 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b32198709740b540954065bab296b6a5b284b0845074b593b193b08380739253905361527632653261324371827152714271807150714071b621b3214270327021707310) = box27658_14_gram210_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b32198709740b540954065bab296b6a5b284b0845074b593b193b08380739253905361527632653261324371827152714271807150714071b621b3214270327021707310 box27658_14_gram210_run0_eq (box27658_14_gram210_run32_eq)

def box27658_14_gram210 : Tree 12 := .close 64 0xb186b176b6a5617586b4b5936493b19395626452b3526352b6218621b490954065ba86b9b5a6b296b6a59174b593b19392539053615265325341b621b32198709740b540954065bab296b6a5b284b0845074b593b193b08380739253905361527632653261324371827152714271807150714071b621b3214270327021707310
private theorem box27658_14_gram210_checked : box27658_14_gram210.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram210_run (by decide +kernel)

def box27658_14_gram208 : Tree 12 := .split 50 0x65bab296b621b296b621b296b621b296b193b62192706197b2969174b593925397409540b28490536132b781b2818271527142712170b7409540b6952174b593b1939053534142709540b384b18491745074763284715471437180715071407132707310 0 7 (116392744772820) box27658_14_gram209 box27658_14_gram210
private theorem box27658_14_gram208_checked : box27658_14_gram208.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram207_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram208_run box27658_14_gram208_left_eq box27658_14_gram208_right_eq box27658_14_gram209_checked box27658_14_gram210_checked

private def box27658_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram207_right.bind (run row27658Orientation.signs 32 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b384b284b18491745074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310))).map Grid.toRows)
private def box27658_14_gram211_run0 : Option (Grid 12) := box27658_14_gram211_run0Rows.map Grid.ofRows
private theorem box27658_14_gram211_run0_eq : (box27658_14_gram207_right.bind (run row27658Orientation.signs 32 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b384b284b18491745074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310)) = box27658_14_gram211_run0 := by decide +kernel

private def box27658_14_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram211_run0.bind (run row27658Orientation.signs 32 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350))).map Grid.toRows)
private def box27658_14_gram211_run32 : Option (Grid 12) := box27658_14_gram211_run32Rows.map Grid.ofRows
private theorem box27658_14_gram211_run32_eq : (box27658_14_gram211_run0.bind (run row27658Orientation.signs 32 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350)) = box27658_14_gram211_run32 := by decide +kernel

private def box27658_14_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram211_run32.bind (run row27658Orientation.signs 18 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b9))).map Grid.toRows)
private def box27658_14_gram211_run64 : Option (Grid 12) := box27658_14_gram211_run64Rows.map Grid.ofRows
private theorem box27658_14_gram211_run64_eq : (box27658_14_gram211_run32.bind (run row27658Orientation.signs 18 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b9)) = box27658_14_gram211_run64 := by decide +kernel

private theorem box27658_14_gram211_run : box27658_14_gram207_right.bind (run row27658Orientation.signs 82 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b384b284b18491745074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310) = box27658_14_gram211_run64 :=
  run_from_eq row27658Orientation.signs 32 50 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b384b284b18491745074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310 box27658_14_gram211_run0_eq (run_from_eq row27658Orientation.signs 32 18 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350 box27658_14_gram211_run32_eq (box27658_14_gram211_run64_eq))

def box27658_14_gram211 : Tree 12 := .close 82 0x65325271321065ba63b932b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b321987043509840974095406197b296b284b1849174b193b6838673925390538471827150715341b621862142704350974095409140b296b384b284b18491745074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310
private theorem box27658_14_gram211_checked : box27658_14_gram211.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram207_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram211_run (by decide +kernel)

def box27658_14_gram207 : Tree 12 := .split 21 0xb19397409053b290927095409174b083905397409540b384407153414031213042538672437132707310 1 7 (-75696514588139) box27658_14_gram208 box27658_14_gram211
private theorem box27658_14_gram207_checked : box27658_14_gram207.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram206_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram207_run box27658_14_gram207_left_eq box27658_14_gram207_right_eq box27658_14_gram208_checked box27658_14_gram211_checked

private def box27658_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram206_right.bind (run row27658Orientation.signs 17 0xb19391744250b7409740b0839053534140319540b384905386724371807150717310))).map Grid.toRows)
private def box27658_14_gram212_run0 : Option (Grid 12) := box27658_14_gram212_run0Rows.map Grid.ofRows
private theorem box27658_14_gram212_run0_eq : (box27658_14_gram206_right.bind (run row27658Orientation.signs 17 0xb19391744250b7409740b0839053534140319540b384905386724371807150717310)) = box27658_14_gram212_run0 := by decide +kernel

private theorem box27658_14_gram212_run : box27658_14_gram206_right.bind (run row27658Orientation.signs 17 0xb19391744250b7409740b0839053534140319540b384905386724371807150717310) = box27658_14_gram212_run0 :=
  box27658_14_gram212_run0_eq

private def box27658_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram212_run0 0 0 1 7 (-75696514588139) false).map Grid.toRows)
private def box27658_14_gram212_left : Option (Grid 12) := box27658_14_gram212_leftRows.map Grid.ofRows
private theorem box27658_14_gram212_left_eq : splitChild? row27658Orientation.signs box27658_14_gram212_run0 0 0 1 7 (-75696514588139) false = box27658_14_gram212_left := by decide +kernel

private def box27658_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram212_run0 0 0 1 7 (-75696514588139) true).map Grid.toRows)
private def box27658_14_gram212_right : Option (Grid 12) := box27658_14_gram212_rightRows.map Grid.ofRows
private theorem box27658_14_gram212_right_eq : splitChild? row27658Orientation.signs box27658_14_gram212_run0 0 0 1 7 (-75696514588139) true = box27658_14_gram212_right := by decide +kernel

private def box27658_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram212_left.bind (run row27658Orientation.signs 17 0xb59395409053954090535031b78153414031b384b184847154714371807150717310))).map Grid.toRows)
private def box27658_14_gram213_run0 : Option (Grid 12) := box27658_14_gram213_run0Rows.map Grid.ofRows
private theorem box27658_14_gram213_run0_eq : (box27658_14_gram212_left.bind (run row27658Orientation.signs 17 0xb59395409053954090535031b78153414031b384b184847154714371807150717310)) = box27658_14_gram213_run0 := by decide +kernel

private theorem box27658_14_gram213_run : box27658_14_gram212_left.bind (run row27658Orientation.signs 17 0xb59395409053954090535031b78153414031b384b184847154714371807150717310) = box27658_14_gram213_run0 :=
  box27658_14_gram213_run0_eq

private def box27658_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram213_run0 0 0 0 7 (121396562453352) false).map Grid.toRows)
private def box27658_14_gram213_left : Option (Grid 12) := box27658_14_gram213_leftRows.map Grid.ofRows
private theorem box27658_14_gram213_left_eq : splitChild? row27658Orientation.signs box27658_14_gram213_run0 0 0 0 7 (121396562453352) false = box27658_14_gram213_left := by decide +kernel

private def box27658_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram213_run0 0 0 0 7 (121396562453352) true).map Grid.toRows)
private def box27658_14_gram213_right : Option (Grid 12) := box27658_14_gram213_rightRows.map Grid.ofRows
private theorem box27658_14_gram213_right_eq : splitChild? row27658Orientation.signs box27658_14_gram213_run0 0 0 0 7 (121396562453352) true = box27658_14_gram213_right := by decide +kernel

private def box27658_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram213_left.bind (run row27658Orientation.signs 10 0xb59397409540905353414031b384437140717310))).map Grid.toRows)
private def box27658_14_gram214_run0 : Option (Grid 12) := box27658_14_gram214_run0Rows.map Grid.ofRows
private theorem box27658_14_gram214_run0_eq : (box27658_14_gram213_left.bind (run row27658Orientation.signs 10 0xb59397409540905353414031b384437140717310)) = box27658_14_gram214_run0 := by decide +kernel

private theorem box27658_14_gram214_run : box27658_14_gram213_left.bind (run row27658Orientation.signs 10 0xb59397409540905353414031b384437140717310) = box27658_14_gram214_run0 :=
  box27658_14_gram214_run0_eq

private def box27658_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram214_run0 0 0 1 7 (-77647582579545) false).map Grid.toRows)
private def box27658_14_gram214_left : Option (Grid 12) := box27658_14_gram214_leftRows.map Grid.ofRows
private theorem box27658_14_gram214_left_eq : splitChild? row27658Orientation.signs box27658_14_gram214_run0 0 0 1 7 (-77647582579545) false = box27658_14_gram214_left := by decide +kernel

private def box27658_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram214_run0 0 0 1 7 (-77647582579545) true).map Grid.toRows)
private def box27658_14_gram214_right : Option (Grid 12) := box27658_14_gram214_rightRows.map Grid.ofRows
private theorem box27658_14_gram214_right_eq : splitChild? row27658Orientation.signs box27658_14_gram214_run0 0 0 1 7 (-77647582579545) true = box27658_14_gram214_right := by decide +kernel

private def box27658_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram214_left.bind (run row27658Orientation.signs 22 0x65936352954065bab695b5936573527390535341504140319540b38490537632547143715071407132707310))).map Grid.toRows)
private def box27658_14_gram215_run0 : Option (Grid 12) := box27658_14_gram215_run0Rows.map Grid.ofRows
private theorem box27658_14_gram215_run0_eq : (box27658_14_gram214_left.bind (run row27658Orientation.signs 22 0x65936352954065bab695b5936573527390535341504140319540b38490537632547143715071407132707310)) = box27658_14_gram215_run0 := by decide +kernel

private theorem box27658_14_gram215_run : box27658_14_gram214_left.bind (run row27658Orientation.signs 22 0x65936352954065bab695b5936573527390535341504140319540b38490537632547143715071407132707310) = box27658_14_gram215_run0 :=
  box27658_14_gram215_run0_eq

def box27658_14_gram215 : Tree 12 := .close 22 0x65936352954065bab695b5936573527390535341504140319540b38490537632547143715071407132707310
private theorem box27658_14_gram215_checked : box27658_14_gram215.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram214_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram215_run (by decide +kernel)

private def box27658_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram214_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b695b284b593b19361526532b2818271527142715341b49021709540914065bab296b384b08491745074b083b67321738073925390537632b7818471547143715071407132707310))).map Grid.toRows)
private def box27658_14_gram216_run0 : Option (Grid 12) := box27658_14_gram216_run0Rows.map Grid.ofRows
private theorem box27658_14_gram216_run0_eq : (box27658_14_gram214_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b695b284b593b19361526532b2818271527142715341b49021709540914065bab296b384b08491745074b083b67321738073925390537632b7818471547143715071407132707310)) = box27658_14_gram216_run0 := by decide +kernel

private def box27658_14_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram216_run0.bind (run row27658Orientation.signs 7 0x21b6b176b6a5b695b284b593b193))).map Grid.toRows)
private def box27658_14_gram216_run32 : Option (Grid 12) := box27658_14_gram216_run32Rows.map Grid.ofRows
private theorem box27658_14_gram216_run32_eq : (box27658_14_gram216_run0.bind (run row27658Orientation.signs 7 0x21b6b176b6a5b695b284b593b193)) = box27658_14_gram216_run32 := by decide +kernel

private theorem box27658_14_gram216_run : box27658_14_gram214_right.bind (run row27658Orientation.signs 39 0x21b6b176b6a5b695b284b593b19361526532b2818271527142715341b49021709540914065bab296b384b08491745074b083b67321738073925390537632b7818471547143715071407132707310) = box27658_14_gram216_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x21b6b176b6a5b695b284b593b19361526532b2818271527142715341b49021709540914065bab296b384b08491745074b083b67321738073925390537632b7818471547143715071407132707310 box27658_14_gram216_run0_eq (box27658_14_gram216_run32_eq)

def box27658_14_gram216 : Tree 12 := .close 39 0x21b6b176b6a5b695b284b593b19361526532b2818271527142715341b49021709540914065bab296b384b08491745074b083b67321738073925390537632b7818471547143715071407132707310
private theorem box27658_14_gram216_checked : box27658_14_gram216.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram214_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram216_run (by decide +kernel)

def box27658_14_gram214 : Tree 12 := .split 10 0xb59397409540905353414031b384437140717310 1 7 (-77647582579545) box27658_14_gram215 box27658_14_gram216
private theorem box27658_14_gram214_checked : box27658_14_gram214.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram214_run box27658_14_gram214_left_eq box27658_14_gram214_right_eq box27658_14_gram215_checked box27658_14_gram216_checked

private def box27658_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram213_right.bind (run row27658Orientation.signs 32 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b6956175a2659265b593b1936573527392535341b5908270954065bab695b384b0849174657352736173217380739053763243718271507140713270217097407310))).map Grid.toRows)
private def box27658_14_gram217_run0 : Option (Grid 12) := box27658_14_gram217_run0Rows.map Grid.ofRows
private theorem box27658_14_gram217_run0_eq : (box27658_14_gram213_right.bind (run row27658Orientation.signs 32 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b6956175a2659265b593b1936573527392535341b5908270954065bab695b384b0849174657352736173217380739053763243718271507140713270217097407310)) = box27658_14_gram217_run0 := by decide +kernel

private def box27658_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram217_run0.bind (run row27658Orientation.signs 17 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b695))).map Grid.toRows)
private def box27658_14_gram217_run32 : Option (Grid 12) := box27658_14_gram217_run32Rows.map Grid.ofRows
private theorem box27658_14_gram217_run32_eq : (box27658_14_gram217_run0.bind (run row27658Orientation.signs 17 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b695)) = box27658_14_gram217_run32 := by decide +kernel

private theorem box27658_14_gram217_run : box27658_14_gram213_right.bind (run row27658Orientation.signs 49 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b6956175a2659265b593b1936573527392535341b5908270954065bab695b384b0849174657352736173217380739053763243718271507140713270217097407310) = box27658_14_gram217_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b6956175a2659265b593b1936573527392535341b5908270954065bab695b384b0849174657352736173217380739053763243718271507140713270217097407310 box27658_14_gram217_run0_eq (box27658_14_gram217_run32_eq)

def box27658_14_gram217 : Tree 12 := .close 49 0x926565a39253a3b29562b352a3526352b28165baa3b9a9b6b5a6b296b176b6a5b6956175a2659265b593b1936573527392535341b5908270954065bab695b384b0849174657352736173217380739053763243718271507140713270217097407310
private theorem box27658_14_gram217_checked : box27658_14_gram217.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram217_run (by decide +kernel)

def box27658_14_gram213 : Tree 12 := .split 17 0xb59395409053954090535031b78153414031b384b184847154714371807150717310 0 7 (121396562453352) box27658_14_gram214 box27658_14_gram217
private theorem box27658_14_gram213_checked : box27658_14_gram213.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram212_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram213_run box27658_14_gram213_left_eq box27658_14_gram213_right_eq box27658_14_gram214_checked box27658_14_gram217_checked

private def box27658_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram212_right.bind (run row27658Orientation.signs 21 0x9174b593974095409053504195409053b7814071534140319540b384b184b08484715471437150717310))).map Grid.toRows)
private def box27658_14_gram218_run0 : Option (Grid 12) := box27658_14_gram218_run0Rows.map Grid.ofRows
private theorem box27658_14_gram218_run0_eq : (box27658_14_gram212_right.bind (run row27658Orientation.signs 21 0x9174b593974095409053504195409053b7814071534140319540b384b184b08484715471437150717310)) = box27658_14_gram218_run0 := by decide +kernel

private theorem box27658_14_gram218_run : box27658_14_gram212_right.bind (run row27658Orientation.signs 21 0x9174b593974095409053504195409053b7814071534140319540b384b184b08484715471437150717310) = box27658_14_gram218_run0 :=
  box27658_14_gram218_run0_eq

private def box27658_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram218_run0 0 0 0 7 (121396562453352) false).map Grid.toRows)
private def box27658_14_gram218_left : Option (Grid 12) := box27658_14_gram218_leftRows.map Grid.ofRows
private theorem box27658_14_gram218_left_eq : splitChild? row27658Orientation.signs box27658_14_gram218_run0 0 0 0 7 (121396562453352) false = box27658_14_gram218_left := by decide +kernel

private def box27658_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram218_run0 0 0 0 7 (121396562453352) true).map Grid.toRows)
private def box27658_14_gram218_right : Option (Grid 12) := box27658_14_gram218_rightRows.map Grid.ofRows
private theorem box27658_14_gram218_right_eq : splitChild? row27658Orientation.signs box27658_14_gram218_run0 0 0 0 7 (121396562453352) true = box27658_14_gram218_right := by decide +kernel

private def box27658_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram218_left.bind (run row27658Orientation.signs 32 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271527153418621b321b49042702170954065bab29691745074b193b283b083b6738273817361732173807392537632437182714071927032709170217097407310))).map Grid.toRows)
private def box27658_14_gram219_run0 : Option (Grid 12) := box27658_14_gram219_run0Rows.map Grid.ofRows
private theorem box27658_14_gram219_run0_eq : (box27658_14_gram218_left.bind (run row27658Orientation.signs 32 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271527153418621b321b49042702170954065bab29691745074b193b283b083b6738273817361732173807392537632437182714071927032709170217097407310)) = box27658_14_gram219_run0 := by decide +kernel

private def box27658_14_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram219_run0.bind (run row27658Orientation.signs 25 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271))).map Grid.toRows)
private def box27658_14_gram219_run32 : Option (Grid 12) := box27658_14_gram219_run32Rows.map Grid.ofRows
private theorem box27658_14_gram219_run32_eq : (box27658_14_gram219_run0.bind (run row27658Orientation.signs 25 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271)) = box27658_14_gram219_run32 := by decide +kernel

private theorem box27658_14_gram219_run : box27658_14_gram218_left.bind (run row27658Orientation.signs 57 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271527153418621b321b49042702170954065bab29691745074b193b283b083b6738273817361732173807392537632437182714071927032709170217097407310) = box27658_14_gram219_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271527153418621b321b49042702170954065bab29691745074b193b283b083b6738273817361732173807392537632437182714071927032709170217097407310 box27658_14_gram219_run0_eq (box27658_14_gram219_run32_eq)

def box27658_14_gram219 : Tree 12 := .close 57 0x817484b281b2b1a2b182a152b13282b1b490b296b6a5a265b284b184b084b593b193b683b083867392539053653284718271527153418621b321b49042702170954065bab29691745074b193b283b083b6738273817361732173807392537632437182714071927032709170217097407310
private theorem box27658_14_gram219_checked : box27658_14_gram219.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram218_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram219_run (by decide +kernel)

private def box27658_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram218_right.bind (run row27658Orientation.signs 32 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b19365326132b28182719270954065bab296b695527491742174b593b193905365325341427097409540b38452749053763243715071407192704270327021707310))).map Grid.toRows)
private def box27658_14_gram220_run0 : Option (Grid 12) := box27658_14_gram220_run0Rows.map Grid.ofRows
private theorem box27658_14_gram220_run0_eq : (box27658_14_gram218_right.bind (run row27658Orientation.signs 32 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b19365326132b28182719270954065bab296b695527491742174b593b193905365325341427097409540b38452749053763243715071407192704270327021707310)) = box27658_14_gram220_run0 := by decide +kernel

private def box27658_14_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram220_run0.bind (run row27658Orientation.signs 16 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b193))).map Grid.toRows)
private def box27658_14_gram220_run32 : Option (Grid 12) := box27658_14_gram220_run32Rows.map Grid.ofRows
private theorem box27658_14_gram220_run32_eq : (box27658_14_gram220_run0.bind (run row27658Orientation.signs 16 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b193)) = box27658_14_gram220_run32 := by decide +kernel

private theorem box27658_14_gram220_run : box27658_14_gram218_right.bind (run row27658Orientation.signs 48 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b19365326132b28182719270954065bab296b695527491742174b593b193905365325341427097409540b38452749053763243715071407192704270327021707310) = box27658_14_gram220_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b19365326132b28182719270954065bab296b695527491742174b593b193905365325341427097409540b38452749053763243715071407192704270327021707310 box27658_14_gram220_run0_eq (box27658_14_gram220_run32_eq)

def box27658_14_gram220 : Tree 12 := .close 48 0x21755263635265ba63b9b593b671b321b296b6a5b69561759265b284b593b19365326132b28182719270954065bab296b695527491742174b593b193905365325341427097409540b38452749053763243715071407192704270327021707310
private theorem box27658_14_gram220_checked : box27658_14_gram220.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram218_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram220_run (by decide +kernel)

def box27658_14_gram218 : Tree 12 := .split 21 0x9174b593974095409053504195409053b7814071534140319540b384b184b08484715471437150717310 0 7 (121396562453352) box27658_14_gram219 box27658_14_gram220
private theorem box27658_14_gram218_checked : box27658_14_gram218.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram212_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram218_run box27658_14_gram218_left_eq box27658_14_gram218_right_eq box27658_14_gram219_checked box27658_14_gram220_checked

def box27658_14_gram212 : Tree 12 := .split 17 0xb19391744250b7409740b0839053534140319540b384905386724371807150717310 1 7 (-75696514588139) box27658_14_gram213 box27658_14_gram218
private theorem box27658_14_gram212_checked : box27658_14_gram212.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram206_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram212_run box27658_14_gram212_left_eq box27658_14_gram212_right_eq box27658_14_gram213_checked box27658_14_gram218_checked

def box27658_14_gram206 : Tree 12 := .split 2 0x54715071 0 7 (118894653613086) box27658_14_gram207 box27658_14_gram212
theorem box27658_14_gram206_checked : box27658_14_gram206.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram196_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram206_run box27658_14_gram206_left_eq box27658_14_gram206_right_eq box27658_14_gram207_checked box27658_14_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
