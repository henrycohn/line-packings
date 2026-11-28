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
private def box27658_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram182_right.bind (run row27658Orientation.signs 4 0x9753954054715071))).map Grid.toRows)
private def box27658_13_gram190_run0 : Option (Grid 12) := box27658_13_gram190_run0Rows.map Grid.ofRows
private theorem box27658_13_gram190_run0_eq : (box27658_13_gram182_right.bind (run row27658Orientation.signs 4 0x9753954054715071)) = box27658_13_gram190_run0 := by decide +kernel

private theorem box27658_13_gram190_run : box27658_13_gram182_right.bind (run row27658Orientation.signs 4 0x9753954054715071) = box27658_13_gram190_run0 :=
  box27658_13_gram190_run0_eq

private def box27658_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram190_run0 0 0 0 7 (119029268621875) false).map Grid.toRows)
private def box27658_13_gram190_left : Option (Grid 12) := box27658_13_gram190_leftRows.map Grid.ofRows
private theorem box27658_13_gram190_left_eq : splitChild? row27658Orientation.signs box27658_13_gram190_run0 0 0 0 7 (119029268621875) false = box27658_13_gram190_left := by decide +kernel

private def box27658_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram190_run0 0 0 0 7 (119029268621875) true).map Grid.toRows)
private def box27658_13_gram190_right : Option (Grid 12) := box27658_13_gram190_rightRows.map Grid.ofRows
private theorem box27658_13_gram190_right_eq : splitChild? row27658Orientation.signs box27658_13_gram190_run0 0 0 0 7 (119029268621875) true = box27658_13_gram190_right := by decide +kernel

private def box27658_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram190_left.bind (run row27658Orientation.signs 25 0xb1939174b29092709740954090539540b083b384905342704350954050749053407153414031213042538672437132707310))).map Grid.toRows)
private def box27658_13_gram191_run0 : Option (Grid 12) := box27658_13_gram191_run0Rows.map Grid.ofRows
private theorem box27658_13_gram191_run0_eq : (box27658_13_gram190_left.bind (run row27658Orientation.signs 25 0xb1939174b29092709740954090539540b083b384905342704350954050749053407153414031213042538672437132707310)) = box27658_13_gram191_run0 := by decide +kernel

private theorem box27658_13_gram191_run : box27658_13_gram190_left.bind (run row27658Orientation.signs 25 0xb1939174b29092709740954090539540b083b384905342704350954050749053407153414031213042538672437132707310) = box27658_13_gram191_run0 :=
  box27658_13_gram191_run0_eq

private def box27658_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram191_run0 0 0 1 7 (-75544055821360) false).map Grid.toRows)
private def box27658_13_gram191_left : Option (Grid 12) := box27658_13_gram191_leftRows.map Grid.ofRows
private theorem box27658_13_gram191_left_eq : splitChild? row27658Orientation.signs box27658_13_gram191_run0 0 0 1 7 (-75544055821360) false = box27658_13_gram191_left := by decide +kernel

private def box27658_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram191_run0 0 0 1 7 (-75544055821360) true).map Grid.toRows)
private def box27658_13_gram191_right : Option (Grid 12) := box27658_13_gram191_rightRows.map Grid.ofRows
private theorem box27658_13_gram191_right_eq : splitChild? row27658Orientation.signs box27658_13_gram191_run0 0 0 1 7 (-75544055821360) true = box27658_13_gram191_right := by decide +kernel

private def box27658_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram191_left.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695b2849174b593905365326132b281827152714271927021709740954021749053534142709540b384b18450749053763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_13_gram192_run0 : Option (Grid 12) := box27658_13_gram192_run0Rows.map Grid.ofRows
private theorem box27658_13_gram192_run0_eq : (box27658_13_gram191_left.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695b2849174b593905365326132b281827152714271927021709740954021749053534142709540b384b18450749053763284715471437180715071407132707310)) = box27658_13_gram192_run0 := by decide +kernel

private def box27658_13_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram192_run0.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695))).map Grid.toRows)
private def box27658_13_gram192_run32 : Option (Grid 12) := box27658_13_gram192_run32Rows.map Grid.ofRows
private theorem box27658_13_gram192_run32_eq : (box27658_13_gram192_run0.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695)) = box27658_13_gram192_run32 := by decide +kernel

private def box27658_13_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram192_run32.bind (run row27658Orientation.signs 22 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593))).map Grid.toRows)
private def box27658_13_gram192_run64 : Option (Grid 12) := box27658_13_gram192_run64Rows.map Grid.ofRows
private theorem box27658_13_gram192_run64_eq : (box27658_13_gram192_run32.bind (run row27658Orientation.signs 22 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593)) = box27658_13_gram192_run64 := by decide +kernel

private theorem box27658_13_gram192_run : box27658_13_gram191_left.bind (run row27658Orientation.signs 86 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695b2849174b593905365326132b281827152714271927021709740954021749053534142709540b384b18450749053763284715471437180715071407132707310) = box27658_13_gram192_run64 :=
  run_from_eq row27658Orientation.signs 32 54 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695b2849174b593905365326132b281827152714271927021709740954021749053534142709540b384b18450749053763284715471437180715071407132707310 box27658_13_gram192_run0_eq (run_from_eq row27658Orientation.signs 32 22 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695 box27658_13_gram192_run32_eq (box27658_13_gram192_run64_eq))

private def box27658_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram192_run64 0 0 0 7 (116418608065461) false).map Grid.toRows)
private def box27658_13_gram192_left : Option (Grid 12) := box27658_13_gram192_leftRows.map Grid.ofRows
private theorem box27658_13_gram192_left_eq : splitChild? row27658Orientation.signs box27658_13_gram192_run64 0 0 0 7 (116418608065461) false = box27658_13_gram192_left := by decide +kernel

private def box27658_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram192_run64 0 0 0 7 (116418608065461) true).map Grid.toRows)
private def box27658_13_gram192_right : Option (Grid 12) := box27658_13_gram192_rightRows.map Grid.ofRows
private theorem box27658_13_gram192_right_eq : splitChild? row27658Orientation.signs box27658_13_gram192_run64 0 0 0 7 (116418608065461) true = box27658_13_gram192_right := by decide +kernel

private def box27658_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram192_left.bind (run row27658Orientation.signs 29 0xb1a2b182a152b13282b1b2818270b296b6a5a265b593b193b6838673817380739253763265325371827152718621b32132709170217097407310))).map Grid.toRows)
private def box27658_13_gram193_run0 : Option (Grid 12) := box27658_13_gram193_run0Rows.map Grid.ofRows
private theorem box27658_13_gram193_run0_eq : (box27658_13_gram192_left.bind (run row27658Orientation.signs 29 0xb1a2b182a152b13282b1b2818270b296b6a5a265b593b193b6838673817380739253763265325371827152718621b32132709170217097407310)) = box27658_13_gram193_run0 := by decide +kernel

private theorem box27658_13_gram193_run : box27658_13_gram192_left.bind (run row27658Orientation.signs 29 0xb1a2b182a152b13282b1b2818270b296b6a5a265b593b193b6838673817380739253763265325371827152718621b32132709170217097407310) = box27658_13_gram193_run0 :=
  box27658_13_gram193_run0_eq

def box27658_13_gram193 : Tree 12 := .close 29 0xb1a2b182a152b13282b1b2818270b296b6a5a265b593b193b6838673817380739253763265325371827152718621b32132709170217097407310
private theorem box27658_13_gram193_checked : box27658_13_gram193.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram192_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram193_run (by decide +kernel)

private def box27658_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram192_right.bind (run row27658Orientation.signs 31 0x21b8b296b6a59265b593b1939253b1a2a152b621954065bab5a6b296b6a5a265b2845074b593615265325271427150714071b621b3219270327021707310))).map Grid.toRows)
private def box27658_13_gram194_run0 : Option (Grid 12) := box27658_13_gram194_run0Rows.map Grid.ofRows
private theorem box27658_13_gram194_run0_eq : (box27658_13_gram192_right.bind (run row27658Orientation.signs 31 0x21b8b296b6a59265b593b1939253b1a2a152b621954065bab5a6b296b6a5a265b2845074b593615265325271427150714071b621b3219270327021707310)) = box27658_13_gram194_run0 := by decide +kernel

private theorem box27658_13_gram194_run : box27658_13_gram192_right.bind (run row27658Orientation.signs 31 0x21b8b296b6a59265b593b1939253b1a2a152b621954065bab5a6b296b6a5a265b2845074b593615265325271427150714071b621b3219270327021707310) = box27658_13_gram194_run0 :=
  box27658_13_gram194_run0_eq

def box27658_13_gram194 : Tree 12 := .close 31 0x21b8b296b6a59265b593b1939253b1a2a152b621954065bab5a6b296b6a5a265b2845074b593615265325271427150714071b621b3219270327021707310
private theorem box27658_13_gram194_checked : box27658_13_gram194.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram192_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram194_run (by decide +kernel)

def box27658_13_gram192 : Tree 12 := .split 86 0x65bab2966152b62165bab2966152b62165bab296b1936152b62165bab29691746152b621974065bab296b593b193925390536152b621954065bab29691749053b6216197b296b593b1939253b6219270974095406197b296917492539053b621b193974095406197b296b695b2849174b593905365326132b281827152714271927021709740954021749053534142709540b384b18450749053763284715471437180715071407132707310 0 7 (116418608065461) box27658_13_gram193 box27658_13_gram194
private theorem box27658_13_gram192_checked : box27658_13_gram192.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram191_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram192_run box27658_13_gram192_left_eq box27658_13_gram192_right_eq box27658_13_gram193_checked box27658_13_gram194_checked

private def box27658_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram191_right.bind (run row27658Orientation.signs 32 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b621862142704350974095409140b296b384b2845074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310))).map Grid.toRows)
private def box27658_13_gram195_run0 : Option (Grid 12) := box27658_13_gram195_run0Rows.map Grid.ofRows
private theorem box27658_13_gram195_run0_eq : (box27658_13_gram191_right.bind (run row27658Orientation.signs 32 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b621862142704350974095409140b296b384b2845074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310)) = box27658_13_gram195_run0 := by decide +kernel

private def box27658_13_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram195_run0.bind (run row27658Orientation.signs 32 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b6218621))).map Grid.toRows)
private def box27658_13_gram195_run32 : Option (Grid 12) := box27658_13_gram195_run32Rows.map Grid.ofRows
private theorem box27658_13_gram195_run32_eq : (box27658_13_gram195_run0.bind (run row27658Orientation.signs 32 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b6218621)) = box27658_13_gram195_run32 := by decide +kernel

private def box27658_13_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram195_run32.bind (run row27658Orientation.signs 9 0x321032b821b8b296b6a59265b593b6838673))).map Grid.toRows)
private def box27658_13_gram195_run64 : Option (Grid 12) := box27658_13_gram195_run64Rows.map Grid.ofRows
private theorem box27658_13_gram195_run64_eq : (box27658_13_gram195_run32.bind (run row27658Orientation.signs 9 0x321032b821b8b296b6a59265b593b6838673)) = box27658_13_gram195_run64 := by decide +kernel

private theorem box27658_13_gram195_run : box27658_13_gram191_right.bind (run row27658Orientation.signs 73 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b621862142704350974095409140b296b384b2845074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310) = box27658_13_gram195_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b621862142704350974095409140b296b384b2845074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310 box27658_13_gram195_run0_eq (run_from_eq row27658Orientation.signs 32 9 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b6218621 box27658_13_gram195_run32_eq (box27658_13_gram195_run64_eq))

def box27658_13_gram195 : Tree 12 := .close 73 0x321032b821b8b296b6a59265b593b68386736352b321954065ba86b96597b296b593b193925390535341b621b32143509840974095406197b296b284b1849174b193925390538471827150715341b621862142704350974095409140b296b384b2845074b1938173807392539053b643647276326132b2818471547153714371827152714271507140713270917021707310
private theorem box27658_13_gram195_checked : box27658_13_gram195.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram191_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram195_run (by decide +kernel)

def box27658_13_gram191 : Tree 12 := .split 25 0xb1939174b29092709740954090539540b083b384905342704350954050749053407153414031213042538672437132707310 1 7 (-75544055821360) box27658_13_gram192 box27658_13_gram195
private theorem box27658_13_gram191_checked : box27658_13_gram191.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram190_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram191_run box27658_13_gram191_left_eq box27658_13_gram191_right_eq box27658_13_gram192_checked box27658_13_gram195_checked

private def box27658_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram190_right.bind (run row27658Orientation.signs 11 0x97409053534140314253867276324371807132707310))).map Grid.toRows)
private def box27658_13_gram196_run0 : Option (Grid 12) := box27658_13_gram196_run0Rows.map Grid.ofRows
private theorem box27658_13_gram196_run0_eq : (box27658_13_gram190_right.bind (run row27658Orientation.signs 11 0x97409053534140314253867276324371807132707310)) = box27658_13_gram196_run0 := by decide +kernel

private theorem box27658_13_gram196_run : box27658_13_gram190_right.bind (run row27658Orientation.signs 11 0x97409053534140314253867276324371807132707310) = box27658_13_gram196_run0 :=
  box27658_13_gram196_run0_eq

private def box27658_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram196_run0 0 0 1 7 (-75544055821360) false).map Grid.toRows)
private def box27658_13_gram196_left : Option (Grid 12) := box27658_13_gram196_leftRows.map Grid.ofRows
private theorem box27658_13_gram196_left_eq : splitChild? row27658Orientation.signs box27658_13_gram196_run0 0 0 1 7 (-75544055821360) false = box27658_13_gram196_left := by decide +kernel

private def box27658_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram196_run0 0 0 1 7 (-75544055821360) true).map Grid.toRows)
private def box27658_13_gram196_right : Option (Grid 12) := box27658_13_gram196_rightRows.map Grid.ofRows
private theorem box27658_13_gram196_right_eq : splitChild? row27658Orientation.signs box27658_13_gram196_run0 0 0 1 7 (-75544055821360) true = box27658_13_gram196_right := by decide +kernel

private def box27658_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram196_left.bind (run row27658Orientation.signs 13 0xb593b7409540b083905353414031b38484715471437150717310))).map Grid.toRows)
private def box27658_13_gram197_run0 : Option (Grid 12) := box27658_13_gram197_run0Rows.map Grid.ofRows
private theorem box27658_13_gram197_run0_eq : (box27658_13_gram196_left.bind (run row27658Orientation.signs 13 0xb593b7409540b083905353414031b38484715471437150717310)) = box27658_13_gram197_run0 := by decide +kernel

private theorem box27658_13_gram197_run : box27658_13_gram196_left.bind (run row27658Orientation.signs 13 0xb593b7409540b083905353414031b38484715471437150717310) = box27658_13_gram197_run0 :=
  box27658_13_gram197_run0_eq

private def box27658_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram197_run0 0 0 0 7 (121639929178289) false).map Grid.toRows)
private def box27658_13_gram197_left : Option (Grid 12) := box27658_13_gram197_leftRows.map Grid.ofRows
private theorem box27658_13_gram197_left_eq : splitChild? row27658Orientation.signs box27658_13_gram197_run0 0 0 0 7 (121639929178289) false = box27658_13_gram197_left := by decide +kernel

private def box27658_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram197_run0 0 0 0 7 (121639929178289) true).map Grid.toRows)
private def box27658_13_gram197_right : Option (Grid 12) := box27658_13_gram197_rightRows.map Grid.ofRows
private theorem box27658_13_gram197_right_eq : splitChild? row27658Orientation.signs box27658_13_gram197_run0 0 0 0 7 (121639929178289) true = box27658_13_gram197_right := by decide +kernel

private def box27658_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram197_left.bind (run row27658Orientation.signs 2 0xb1939174))).map Grid.toRows)
private def box27658_13_gram198_run0 : Option (Grid 12) := box27658_13_gram198_run0Rows.map Grid.ofRows
private theorem box27658_13_gram198_run0_eq : (box27658_13_gram197_left.bind (run row27658Orientation.signs 2 0xb1939174)) = box27658_13_gram198_run0 := by decide +kernel

private theorem box27658_13_gram198_run : box27658_13_gram197_left.bind (run row27658Orientation.signs 2 0xb1939174) = box27658_13_gram198_run0 :=
  box27658_13_gram198_run0_eq

private def box27658_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram198_run0 0 0 1 7 (-77592964792120) false).map Grid.toRows)
private def box27658_13_gram198_left : Option (Grid 12) := box27658_13_gram198_leftRows.map Grid.ofRows
private theorem box27658_13_gram198_left_eq : splitChild? row27658Orientation.signs box27658_13_gram198_run0 0 0 1 7 (-77592964792120) false = box27658_13_gram198_left := by decide +kernel

private def box27658_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram198_run0 0 0 1 7 (-77592964792120) true).map Grid.toRows)
private def box27658_13_gram198_right : Option (Grid 12) := box27658_13_gram198_rightRows.map Grid.ofRows
private theorem box27658_13_gram198_right_eq : splitChild? row27658Orientation.signs box27658_13_gram198_run0 0 0 1 7 (-77592964792120) true = box27658_13_gram198_right := by decide +kernel

private def box27658_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram198_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab5a6b6a5b695b5936573527390535341954065bab695b38490537632547143715071407132707310))).map Grid.toRows)
private def box27658_13_gram199_run0 : Option (Grid 12) := box27658_13_gram199_run0Rows.map Grid.ofRows
private theorem box27658_13_gram199_run0_eq : (box27658_13_gram198_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab5a6b6a5b695b5936573527390535341954065bab695b38490537632547143715071407132707310)) = box27658_13_gram199_run0 := by decide +kernel

private theorem box27658_13_gram199_run : box27658_13_gram198_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab5a6b6a5b695b5936573527390535341954065bab695b38490537632547143715071407132707310) = box27658_13_gram199_run0 :=
  box27658_13_gram199_run0_eq

def box27658_13_gram199 : Tree 12 := .close 25 0x659395636352954065bab5a6b6a5b695b5936573527390535341954065bab695b38490537632547143715071407132707310
private theorem box27658_13_gram199_checked : box27658_13_gram199.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram198_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram199_run (by decide +kernel)

private def box27658_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram198_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284b5936532b2818271527142715341b4902170954065bab296b0845074b593b083b67321738073925390537632b78184715471537143715071407132707310))).map Grid.toRows)
private def box27658_13_gram200_run0 : Option (Grid 12) := box27658_13_gram200_run0Rows.map Grid.ofRows
private theorem box27658_13_gram200_run0_eq : (box27658_13_gram198_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284b5936532b2818271527142715341b4902170954065bab296b0845074b593b083b67321738073925390537632b78184715471537143715071407132707310)) = box27658_13_gram200_run0 := by decide +kernel

private def box27658_13_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram200_run0.bind (run row27658Orientation.signs 2 0xb2a5a265))).map Grid.toRows)
private def box27658_13_gram200_run32 : Option (Grid 12) := box27658_13_gram200_run32Rows.map Grid.ofRows
private theorem box27658_13_gram200_run32_eq : (box27658_13_gram200_run0.bind (run row27658Orientation.signs 2 0xb2a5a265)) = box27658_13_gram200_run32 := by decide +kernel

private theorem box27658_13_gram200_run : box27658_13_gram198_right.bind (run row27658Orientation.signs 34 0xb2a5a265b284b5936532b2818271527142715341b4902170954065bab296b0845074b593b083b67321738073925390537632b78184715471537143715071407132707310) = box27658_13_gram200_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xb2a5a265b284b5936532b2818271527142715341b4902170954065bab296b0845074b593b083b67321738073925390537632b78184715471537143715071407132707310 box27658_13_gram200_run0_eq (box27658_13_gram200_run32_eq)

def box27658_13_gram200 : Tree 12 := .close 34 0xb2a5a265b284b5936532b2818271527142715341b4902170954065bab296b0845074b593b083b67321738073925390537632b78184715471537143715071407132707310
private theorem box27658_13_gram200_checked : box27658_13_gram200.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram198_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram200_run (by decide +kernel)

def box27658_13_gram198 : Tree 12 := .split 2 0xb1939174 1 7 (-77592964792120) box27658_13_gram199 box27658_13_gram200
private theorem box27658_13_gram198_checked : box27658_13_gram198.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram197_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram198_run box27658_13_gram198_left_eq box27658_13_gram198_right_eq box27658_13_gram199_checked box27658_13_gram200_checked

private def box27658_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram197_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6b6a5b6956175b0849174b593b193b08352739053653253414031987098409740954065bab695b384657352736173807390539143763243715071407132707310))).map Grid.toRows)
private def box27658_13_gram201_run0 : Option (Grid 12) := box27658_13_gram201_run0Rows.map Grid.ofRows
private theorem box27658_13_gram201_run0_eq : (box27658_13_gram197_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6b6a5b6956175b0849174b593b193b08352739053653253414031987098409740954065bab695b384657352736173807390539143763243715071407132707310)) = box27658_13_gram201_run0 := by decide +kernel

private def box27658_13_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram201_run0.bind (run row27658Orientation.signs 18 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6))).map Grid.toRows)
private def box27658_13_gram201_run32 : Option (Grid 12) := box27658_13_gram201_run32Rows.map Grid.ofRows
private theorem box27658_13_gram201_run32_eq : (box27658_13_gram201_run0.bind (run row27658Orientation.signs 18 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6)) = box27658_13_gram201_run32 := by decide +kernel

private theorem box27658_13_gram201_run : box27658_13_gram197_right.bind (run row27658Orientation.signs 50 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6b6a5b6956175b0849174b593b193b08352739053653253414031987098409740954065bab695b384657352736173807390539143763243715071407132707310) = box27658_13_gram201_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6b6a5b6956175b0849174b593b193b08352739053653253414031987098409740954065bab695b384657352736173807390539143763243715071407132707310 box27658_13_gram201_run0_eq (box27658_13_gram201_run32_eq)

def box27658_13_gram201 : Tree 12 := .close 50 0xb186b1768176b6a5617586b46493b193b68363526532b78186716471b49065ba86b9b5a6b6a5b6956175b0849174b593b193b08352739053653253414031987098409740954065bab695b384657352736173807390539143763243715071407132707310
private theorem box27658_13_gram201_checked : box27658_13_gram201.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram201_run (by decide +kernel)

def box27658_13_gram197 : Tree 12 := .split 13 0xb593b7409540b083905353414031b38484715471437150717310 0 7 (121639929178289) box27658_13_gram198 box27658_13_gram201
private theorem box27658_13_gram197_checked : box27658_13_gram197.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram197_run box27658_13_gram197_left_eq box27658_13_gram197_right_eq box27658_13_gram198_checked box27658_13_gram201_checked

private def box27658_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram196_right.bind (run row27658Orientation.signs 32 0x86716197b593b1936132974095406197917421749053b7815041b29092704270b74097409540b193b08390534071534140319540b384b184b0849174763284715471437182715071327021707310))).map Grid.toRows)
private def box27658_13_gram202_run0 : Option (Grid 12) := box27658_13_gram202_run0Rows.map Grid.ofRows
private theorem box27658_13_gram202_run0_eq : (box27658_13_gram196_right.bind (run row27658Orientation.signs 32 0x86716197b593b1936132974095406197917421749053b7815041b29092704270b74097409540b193b08390534071534140319540b384b184b0849174763284715471437182715071327021707310)) = box27658_13_gram202_run0 := by decide +kernel

private def box27658_13_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram202_run0.bind (run row27658Orientation.signs 7 0x86716197b593b193613297409540))).map Grid.toRows)
private def box27658_13_gram202_run32 : Option (Grid 12) := box27658_13_gram202_run32Rows.map Grid.ofRows
private theorem box27658_13_gram202_run32_eq : (box27658_13_gram202_run0.bind (run row27658Orientation.signs 7 0x86716197b593b193613297409540)) = box27658_13_gram202_run32 := by decide +kernel

private theorem box27658_13_gram202_run : box27658_13_gram196_right.bind (run row27658Orientation.signs 39 0x86716197b593b1936132974095406197917421749053b7815041b29092704270b74097409540b193b08390534071534140319540b384b184b0849174763284715471437182715071327021707310) = box27658_13_gram202_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x86716197b593b1936132974095406197917421749053b7815041b29092704270b74097409540b193b08390534071534140319540b384b184b0849174763284715471437182715071327021707310 box27658_13_gram202_run0_eq (box27658_13_gram202_run32_eq)

private def box27658_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram202_run32 0 0 0 7 (121639929178289) false).map Grid.toRows)
private def box27658_13_gram202_left : Option (Grid 12) := box27658_13_gram202_leftRows.map Grid.ofRows
private theorem box27658_13_gram202_left_eq : splitChild? row27658Orientation.signs box27658_13_gram202_run32 0 0 0 7 (121639929178289) false = box27658_13_gram202_left := by decide +kernel

private def box27658_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram202_run32 0 0 0 7 (121639929178289) true).map Grid.toRows)
private def box27658_13_gram202_right : Option (Grid 12) := box27658_13_gram202_rightRows.map Grid.ofRows
private theorem box27658_13_gram202_right_eq : splitChild? row27658Orientation.signs box27658_13_gram202_run32 0 0 0 7 (121639929178289) true = box27658_13_gram202_right := by decide +kernel

private def box27658_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram202_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b284b593b68386739253635265328471827153418621b321b4904270954065bab2965074b683b083b6738673817380739253863276326132b28143718271527140718621327021707310))).map Grid.toRows)
private def box27658_13_gram203_run0 : Option (Grid 12) := box27658_13_gram203_run0Rows.map Grid.ofRows
private theorem box27658_13_gram203_run0_eq : (box27658_13_gram202_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b284b593b68386739253635265328471827153418621b321b4904270954065bab2965074b683b083b6738673817380739253863276326132b28143718271527140718621327021707310)) = box27658_13_gram203_run0 := by decide +kernel

private def box27658_13_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram203_run0.bind (run row27658Orientation.signs 8 0xb296b6a59265b284b593b68386739253))).map Grid.toRows)
private def box27658_13_gram203_run32 : Option (Grid 12) := box27658_13_gram203_run32Rows.map Grid.ofRows
private theorem box27658_13_gram203_run32_eq : (box27658_13_gram203_run0.bind (run row27658Orientation.signs 8 0xb296b6a59265b284b593b68386739253)) = box27658_13_gram203_run32 := by decide +kernel

private theorem box27658_13_gram203_run : box27658_13_gram202_left.bind (run row27658Orientation.signs 40 0xb296b6a59265b284b593b68386739253635265328471827153418621b321b4904270954065bab2965074b683b083b6738673817380739253863276326132b28143718271527140718621327021707310) = box27658_13_gram203_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb296b6a59265b284b593b68386739253635265328471827153418621b321b4904270954065bab2965074b683b083b6738673817380739253863276326132b28143718271527140718621327021707310 box27658_13_gram203_run0_eq (box27658_13_gram203_run32_eq)

def box27658_13_gram203 : Tree 12 := .close 40 0xb296b6a59265b284b593b68386739253635265328471827153418621b321b4904270954065bab2965074b683b083b6738673817380739253863276326132b28143718271527140718621327021707310
private theorem box27658_13_gram203_checked : box27658_13_gram203.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram202_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram203_run (by decide +kernel)

private def box27658_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram202_right.bind (run row27658Orientation.signs 32 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab69552742174b593b193b083905365326132b281827153415041927042709540b384b084527491742174905376324371807150714071987042703270217097407310))).map Grid.toRows)
private def box27658_13_gram204_run0 : Option (Grid 12) := box27658_13_gram204_run0Rows.map Grid.ofRows
private theorem box27658_13_gram204_run0_eq : (box27658_13_gram202_right.bind (run row27658Orientation.signs 32 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab69552742174b593b193b083905365326132b281827153415041927042709540b384b084527491742174905376324371807150714071987042703270217097407310)) = box27658_13_gram204_run0 := by decide +kernel

private def box27658_13_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram204_run0.bind (run row27658Orientation.signs 32 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab695))).map Grid.toRows)
private def box27658_13_gram204_run32 : Option (Grid 12) := box27658_13_gram204_run32Rows.map Grid.ofRows
private theorem box27658_13_gram204_run32_eq : (box27658_13_gram204_run0.bind (run row27658Orientation.signs 32 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab695)) = box27658_13_gram204_run32 := by decide +kernel

private theorem box27658_13_gram204_run : box27658_13_gram202_right.bind (run row27658Orientation.signs 64 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab69552742174b593b193b083905365326132b281827153415041927042709540b384b084527491742174905376324371807150714071987042703270217097407310) = box27658_13_gram204_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab69552742174b593b193b083905365326132b281827153415041927042709540b384b084527491742174905376324371807150714071987042703270217097407310 box27658_13_gram204_run0_eq (box27658_13_gram204_run32_eq)

def box27658_13_gram204 : Tree 12 := .close 64 0x81b6b186b1768176b6a5617586b4b593b68386b1b781b67186716471b321b49065ba86b9b5a6b296b176b6a5b695647561759265b284b5936532954065bab69552742174b593b193b083905365326132b281827153415041927042709540b384b084527491742174905376324371807150714071987042703270217097407310
private theorem box27658_13_gram204_checked : box27658_13_gram204.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram202_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram204_run (by decide +kernel)

def box27658_13_gram202 : Tree 12 := .split 39 0x86716197b593b1936132974095406197917421749053b7815041b29092704270b74097409540b193b08390534071534140319540b384b184b0849174763284715471437182715071327021707310 0 7 (121639929178289) box27658_13_gram203 box27658_13_gram204
private theorem box27658_13_gram202_checked : box27658_13_gram202.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram196_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram202_run box27658_13_gram202_left_eq box27658_13_gram202_right_eq box27658_13_gram203_checked box27658_13_gram204_checked

def box27658_13_gram196 : Tree 12 := .split 11 0x97409053534140314253867276324371807132707310 1 7 (-75544055821360) box27658_13_gram197 box27658_13_gram202
private theorem box27658_13_gram196_checked : box27658_13_gram196.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram190_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram196_run box27658_13_gram196_left_eq box27658_13_gram196_right_eq box27658_13_gram197_checked box27658_13_gram202_checked

def box27658_13_gram190 : Tree 12 := .split 4 0x9753954054715071 0 7 (119029268621875) box27658_13_gram191 box27658_13_gram196
theorem box27658_13_gram190_checked : box27658_13_gram190.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram182_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram190_run box27658_13_gram190_left_eq box27658_13_gram190_right_eq box27658_13_gram191_checked box27658_13_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
