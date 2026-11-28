module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds

/-! # Gram checks for row 22839 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram16_left.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_0_gram17_run0 : Option (Grid 12) := box22839_0_gram17_run0Rows.map Grid.ofRows
private theorem box22839_0_gram17_run0_eq : (box22839_0_gram16_left.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_0_gram17_run0 := by decide +kernel

private theorem box22839_0_gram17_run : box22839_0_gram16_left.bind (run row22839Orientation.signs 2 0x64904051) = box22839_0_gram17_run0 :=
  box22839_0_gram17_run0_eq

private def box22839_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram17_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box22839_0_gram17_left : Option (Grid 12) := box22839_0_gram17_leftRows.map Grid.ofRows
private theorem box22839_0_gram17_left_eq : splitChild? row22839Orientation.signs box22839_0_gram17_run0 0 0 0 5 (160921300411226) false = box22839_0_gram17_left := by decide +kernel

private def box22839_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram17_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box22839_0_gram17_right : Option (Grid 12) := box22839_0_gram17_rightRows.map Grid.ofRows
private theorem box22839_0_gram17_right_eq : splitChild? row22839Orientation.signs box22839_0_gram17_run0 0 0 0 5 (160921300411226) true = box22839_0_gram17_right := by decide +kernel

private def box22839_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram17_left.bind (run row22839Orientation.signs 32 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b0527532735140518531502164909560b46021509540654091402130531032107385b265b0526052405150216490956021506540213032106052405185315021215065405310))).map Grid.toRows)
private def box22839_0_gram18_run0 : Option (Grid 12) := box22839_0_gram18_run0Rows.map Grid.ofRows
private theorem box22839_0_gram18_run0_eq : (box22839_0_gram17_left.bind (run row22839Orientation.signs 32 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b0527532735140518531502164909560b46021509540654091402130531032107385b265b0526052405150216490956021506540213032106052405185315021215065405310)) = box22839_0_gram18_run0 := by decide +kernel

private def box22839_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram18_run0.bind (run row22839Orientation.signs 32 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b05275327351))).map Grid.toRows)
private def box22839_0_gram18_run32 : Option (Grid 12) := box22839_0_gram18_run32Rows.map Grid.ofRows
private theorem box22839_0_gram18_run32_eq : (box22839_0_gram18_run0.bind (run row22839Orientation.signs 32 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b05275327351)) = box22839_0_gram18_run32 := by decide +kernel

private def box22839_0_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram18_run32.bind (run row22839Orientation.signs 32 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b052))).map Grid.toRows)
private def box22839_0_gram18_run64 : Option (Grid 12) := box22839_0_gram18_run64Rows.map Grid.ofRows
private theorem box22839_0_gram18_run64_eq : (box22839_0_gram18_run32.bind (run row22839Orientation.signs 32 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b052)) = box22839_0_gram18_run64 := by decide +kernel

private def box22839_0_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram18_run64.bind (run row22839Orientation.signs 14 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a674))).map Grid.toRows)
private def box22839_0_gram18_run96 : Option (Grid 12) := box22839_0_gram18_run96Rows.map Grid.ofRows
private theorem box22839_0_gram18_run96_eq : (box22839_0_gram18_run64.bind (run row22839Orientation.signs 14 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a674)) = box22839_0_gram18_run96 := by decide +kernel

private theorem box22839_0_gram18_run : box22839_0_gram17_left.bind (run row22839Orientation.signs 110 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b0527532735140518531502164909560b46021509540654091402130531032107385b265b0526052405150216490956021506540213032106052405185315021215065405310) = box22839_0_gram18_run96 :=
  run_from_eq row22839Orientation.signs 32 78 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b0527532735140518531502164909560b46021509540654091402130531032107385b265b0526052405150216490956021506540213032106052405185315021215065405310 box22839_0_gram18_run0_eq (run_from_eq row22839Orientation.signs 32 46 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b05275327351 box22839_0_gram18_run32_eq (run_from_eq row22839Orientation.signs 32 14 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b052 box22839_0_gram18_run64_eq (box22839_0_gram18_run96_eq)))

def box22839_0_gram18 : Tree 12 := .close 110 0x84214250215082402130321084ba54bab8a9a587a5b6a6b5b895a6749853a75376428532753282717351425185318231b8215021b9609560b4604260215095402130532053103210a398a5b6a6b5b175b7a471949853a7539753b0527532813282717351405182315021b460b1602150b740654021305320612053103210a587a79573858475b265b065a6947094b054a5739753b062b0527532735140518531502164909560b46021509540654091402130531032107385b265b0526052405150216490956021506540213032106052405185315021215065405310
private theorem box22839_0_gram18_checked : box22839_0_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram18_run (by decide +kernel)

private theorem box22839_0_gram19_run : box22839_0_gram17_right.bind (run row22839Orientation.signs 0 0x0) = box22839_0_gram17_right :=
  run_from_zero row22839Orientation.signs 0 box22839_0_gram17_right

private def box22839_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram17_right 0 0 4 5 (134529856135711) false).map Grid.toRows)
private def box22839_0_gram19_left : Option (Grid 12) := box22839_0_gram19_leftRows.map Grid.ofRows
private theorem box22839_0_gram19_left_eq : splitChild? row22839Orientation.signs box22839_0_gram17_right 0 0 4 5 (134529856135711) false = box22839_0_gram19_left := by decide +kernel

private def box22839_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram17_right 0 0 4 5 (134529856135711) true).map Grid.toRows)
private def box22839_0_gram19_right : Option (Grid 12) := box22839_0_gram19_rightRows.map Grid.ofRows
private theorem box22839_0_gram19_right_eq : splitChild? row22839Orientation.signs box22839_0_gram17_right 0 0 4 5 (134529856135711) true = box22839_0_gram19_right := by decide +kernel

private def box22839_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram19_left.bind (run row22839Orientation.signs 2 0x40519541))).map Grid.toRows)
private def box22839_0_gram20_run0 : Option (Grid 12) := box22839_0_gram20_run0Rows.map Grid.ofRows
private theorem box22839_0_gram20_run0_eq : (box22839_0_gram19_left.bind (run row22839Orientation.signs 2 0x40519541)) = box22839_0_gram20_run0 := by decide +kernel

private theorem box22839_0_gram20_run : box22839_0_gram19_left.bind (run row22839Orientation.signs 2 0x40519541) = box22839_0_gram20_run0 :=
  box22839_0_gram20_run0_eq

private def box22839_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram20_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22839_0_gram20_left : Option (Grid 12) := box22839_0_gram20_leftRows.map Grid.ofRows
private theorem box22839_0_gram20_left_eq : splitChild? row22839Orientation.signs box22839_0_gram20_run0 0 0 0 5 (182539309728336) false = box22839_0_gram20_left := by decide +kernel

private def box22839_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram20_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22839_0_gram20_right : Option (Grid 12) := box22839_0_gram20_rightRows.map Grid.ofRows
private theorem box22839_0_gram20_right_eq : splitChild? row22839Orientation.signs box22839_0_gram20_run0 0 0 0 5 (182539309728336) true = box22839_0_gram20_right := by decide +kernel

private def box22839_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram20_left.bind (run row22839Orientation.signs 20 0x8574854184bab895b890b960b460b054b460b06264909540b265b054605280514051853165405310))).map Grid.toRows)
private def box22839_0_gram21_run0 : Option (Grid 12) := box22839_0_gram21_run0Rows.map Grid.ofRows
private theorem box22839_0_gram21_run0_eq : (box22839_0_gram20_left.bind (run row22839Orientation.signs 20 0x8574854184bab895b890b960b460b054b460b06264909540b265b054605280514051853165405310)) = box22839_0_gram21_run0 := by decide +kernel

private theorem box22839_0_gram21_run : box22839_0_gram20_left.bind (run row22839Orientation.signs 20 0x8574854184bab895b890b960b460b054b460b06264909540b265b054605280514051853165405310) = box22839_0_gram21_run0 :=
  box22839_0_gram21_run0_eq

def box22839_0_gram21 : Tree 12 := .close 20 0x8574854184bab895b890b960b460b054b460b06264909540b265b054605280514051853165405310
private theorem box22839_0_gram21_checked : box22839_0_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram21_run (by decide +kernel)

private def box22839_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram20_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_0_gram22_run0 : Option (Grid 12) := box22839_0_gram22_run0Rows.map Grid.ofRows
private theorem box22839_0_gram22_run0_eq : (box22839_0_gram20_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_0_gram22_run0 := by decide +kernel

private theorem box22839_0_gram22_run : box22839_0_gram20_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_0_gram22_run0 :=
  box22839_0_gram22_run0_eq

private def box22839_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram22_run0 0 0 4 5 (122925278984088) false).map Grid.toRows)
private def box22839_0_gram22_left : Option (Grid 12) := box22839_0_gram22_leftRows.map Grid.ofRows
private theorem box22839_0_gram22_left_eq : splitChild? row22839Orientation.signs box22839_0_gram22_run0 0 0 4 5 (122925278984088) false = box22839_0_gram22_left := by decide +kernel

private def box22839_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram22_run0 0 0 4 5 (122925278984088) true).map Grid.toRows)
private def box22839_0_gram22_right : Option (Grid 12) := box22839_0_gram22_rightRows.map Grid.ofRows
private theorem box22839_0_gram22_right_eq : splitChild? row22839Orientation.signs box22839_0_gram22_run0 0 0 4 5 (122925278984088) true = box22839_0_gram22_right := by decide +kernel

private def box22839_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram22_left.bind (run row22839Orientation.signs 2 0xa1547154))).map Grid.toRows)
private def box22839_0_gram23_run0 : Option (Grid 12) := box22839_0_gram23_run0Rows.map Grid.ofRows
private theorem box22839_0_gram23_run0_eq : (box22839_0_gram22_left.bind (run row22839Orientation.signs 2 0xa1547154)) = box22839_0_gram23_run0 := by decide +kernel

private theorem box22839_0_gram23_run : box22839_0_gram22_left.bind (run row22839Orientation.signs 2 0xa1547154) = box22839_0_gram23_run0 :=
  box22839_0_gram23_run0_eq

private def box22839_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram23_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box22839_0_gram23_left : Option (Grid 12) := box22839_0_gram23_leftRows.map Grid.ofRows
private theorem box22839_0_gram23_left_eq : splitChild? row22839Orientation.signs box22839_0_gram23_run0 0 0 0 5 (193348314386891) false = box22839_0_gram23_left := by decide +kernel

private def box22839_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram23_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box22839_0_gram23_right : Option (Grid 12) := box22839_0_gram23_rightRows.map Grid.ofRows
private theorem box22839_0_gram23_right_eq : splitChild? row22839Orientation.signs box22839_0_gram23_run0 0 0 0 5 (193348314386891) true = box22839_0_gram23_right := by decide +kernel

private def box22839_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram23_left.bind (run row22839Orientation.signs 23 0x84bab4a8b895b8a49853853284328271b960b460b0544253b0626052954084303210b26543514051215065405310))).map Grid.toRows)
private def box22839_0_gram24_run0 : Option (Grid 12) := box22839_0_gram24_run0Rows.map Grid.ofRows
private theorem box22839_0_gram24_run0_eq : (box22839_0_gram23_left.bind (run row22839Orientation.signs 23 0x84bab4a8b895b8a49853853284328271b960b460b0544253b0626052954084303210b26543514051215065405310)) = box22839_0_gram24_run0 := by decide +kernel

private theorem box22839_0_gram24_run : box22839_0_gram23_left.bind (run row22839Orientation.signs 23 0x84bab4a8b895b8a49853853284328271b960b460b0544253b0626052954084303210b26543514051215065405310) = box22839_0_gram24_run0 :=
  box22839_0_gram24_run0_eq

def box22839_0_gram24 : Tree 12 := .close 23 0x84bab4a8b895b8a49853853284328271b960b460b0544253b0626052954084303210b26543514051215065405310
private theorem box22839_0_gram24_checked : box22839_0_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram24_run (by decide +kernel)

private def box22839_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram23_right.bind (run row22839Orientation.signs 32 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a083985342532153a243605285328021a64065403210a3989754a08382719541a04180216490a354985342532153954391439043605280328271435140513250215065405310))).map Grid.toRows)
private def box22839_0_gram25_run0 : Option (Grid 12) := box22839_0_gram25_run0Rows.map Grid.ofRows
private theorem box22839_0_gram25_run0_eq : (box22839_0_gram23_right.bind (run row22839Orientation.signs 32 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a083985342532153a243605285328021a64065403210a3989754a08382719541a04180216490a354985342532153954391439043605280328271435140513250215065405310)) = box22839_0_gram25_run0 := by decide +kernel

private def box22839_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram25_run0.bind (run row22839Orientation.signs 27 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a08398534253))).map Grid.toRows)
private def box22839_0_gram25_run32 : Option (Grid 12) := box22839_0_gram25_run32Rows.map Grid.ofRows
private theorem box22839_0_gram25_run32_eq : (box22839_0_gram25_run0.bind (run row22839Orientation.signs 27 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a08398534253)) = box22839_0_gram25_run32 := by decide +kernel

private theorem box22839_0_gram25_run : box22839_0_gram23_right.bind (run row22839Orientation.signs 59 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a083985342532153a243605285328021a64065403210a3989754a08382719541a04180216490a354985342532153954391439043605280328271435140513250215065405310) = box22839_0_gram25_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a083985342532153a243605285328021a64065403210a3989754a08382719541a04180216490a354985342532153954391439043605280328271435140513250215065405310 box22839_0_gram25_run0_eq (box22839_0_gram25_run32_eq)

def box22839_0_gram25 : Tree 12 := .close 59 0x64b5b4a5b465a574a754753265ba73a8a587a5b6a6b5a79585a4a354a53285328432a640654084303210a398a5b6a283a083985342532153a243605285328021a64065403210a3989754a08382719541a04180216490a354985342532153954391439043605280328271435140513250215065405310
private theorem box22839_0_gram25_checked : box22839_0_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram25_run (by decide +kernel)

def box22839_0_gram23 : Tree 12 := .split 2 0xa1547154 0 5 (193348314386891) box22839_0_gram24 box22839_0_gram25
private theorem box22839_0_gram23_checked : box22839_0_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram23_run box22839_0_gram23_left_eq box22839_0_gram23_right_eq box22839_0_gram24_checked box22839_0_gram25_checked

private def box22839_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram22_right.bind (run row22839Orientation.signs 8 0xa39898a39541a041a354a15491434351))).map Grid.toRows)
private def box22839_0_gram26_run0 : Option (Grid 12) := box22839_0_gram26_run0Rows.map Grid.ofRows
private theorem box22839_0_gram26_run0_eq : (box22839_0_gram22_right.bind (run row22839Orientation.signs 8 0xa39898a39541a041a354a15491434351)) = box22839_0_gram26_run0 := by decide +kernel

private theorem box22839_0_gram26_run : box22839_0_gram22_right.bind (run row22839Orientation.signs 8 0xa39898a39541a041a354a15491434351) = box22839_0_gram26_run0 :=
  box22839_0_gram26_run0_eq

private def box22839_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram26_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box22839_0_gram26_left : Option (Grid 12) := box22839_0_gram26_leftRows.map Grid.ofRows
private theorem box22839_0_gram26_left_eq : splitChild? row22839Orientation.signs box22839_0_gram26_run0 0 0 0 5 (193348314386891) false = box22839_0_gram26_left := by decide +kernel

private def box22839_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram26_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box22839_0_gram26_right : Option (Grid 12) := box22839_0_gram26_rightRows.map Grid.ofRows
private theorem box22839_0_gram26_right_eq : splitChild? row22839Orientation.signs box22839_0_gram26_run0 0 0 0 5 (193348314386891) true = box22839_0_gram26_right := by decide +kernel

private def box22839_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram26_left.bind (run row22839Orientation.signs 24 0xa5b6a6b5a640a5406540a5b6a054a083a0418021a5906490a6409540a354a08360528271435180514051215065405310))).map Grid.toRows)
private def box22839_0_gram27_run0 : Option (Grid 12) := box22839_0_gram27_run0Rows.map Grid.ofRows
private theorem box22839_0_gram27_run0_eq : (box22839_0_gram26_left.bind (run row22839Orientation.signs 24 0xa5b6a6b5a640a5406540a5b6a054a083a0418021a5906490a6409540a354a08360528271435180514051215065405310)) = box22839_0_gram27_run0 := by decide +kernel

private theorem box22839_0_gram27_run : box22839_0_gram26_left.bind (run row22839Orientation.signs 24 0xa5b6a6b5a640a5406540a5b6a054a083a0418021a5906490a6409540a354a08360528271435180514051215065405310) = box22839_0_gram27_run0 :=
  box22839_0_gram27_run0_eq

def box22839_0_gram27 : Tree 12 := .close 24 0xa5b6a6b5a640a5406540a5b6a054a083a0418021a5906490a6409540a354a08360528271435180514051215065405310
private theorem box22839_0_gram27_checked : box22839_0_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram27_run (by decide +kernel)

private def box22839_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram26_right.bind (run row22839Orientation.signs 32 0x85a48451843085a9a5b6a6b580a4a054659398536352853284328271a590a6403210a5b66593a0832153635280216490a6403240a398a095a3546593a08398534253215395439043635280328271435140513250215065405310))).map Grid.toRows)
private def box22839_0_gram28_run0 : Option (Grid 12) := box22839_0_gram28_run0Rows.map Grid.ofRows
private theorem box22839_0_gram28_run0_eq : (box22839_0_gram26_right.bind (run row22839Orientation.signs 32 0x85a48451843085a9a5b6a6b580a4a054659398536352853284328271a590a6403210a5b66593a0832153635280216490a6403240a398a095a3546593a08398534253215395439043635280328271435140513250215065405310)) = box22839_0_gram28_run0 := by decide +kernel

private def box22839_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram28_run0.bind (run row22839Orientation.signs 13 0x85a48451843085a9a5b6a6b580a4a05465939853635285328432))).map Grid.toRows)
private def box22839_0_gram28_run32 : Option (Grid 12) := box22839_0_gram28_run32Rows.map Grid.ofRows
private theorem box22839_0_gram28_run32_eq : (box22839_0_gram28_run0.bind (run row22839Orientation.signs 13 0x85a48451843085a9a5b6a6b580a4a05465939853635285328432)) = box22839_0_gram28_run32 := by decide +kernel

private theorem box22839_0_gram28_run : box22839_0_gram26_right.bind (run row22839Orientation.signs 45 0x85a48451843085a9a5b6a6b580a4a054659398536352853284328271a590a6403210a5b66593a0832153635280216490a6403240a398a095a3546593a08398534253215395439043635280328271435140513250215065405310) = box22839_0_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x85a48451843085a9a5b6a6b580a4a054659398536352853284328271a590a6403210a5b66593a0832153635280216490a6403240a398a095a3546593a08398534253215395439043635280328271435140513250215065405310 box22839_0_gram28_run0_eq (box22839_0_gram28_run32_eq)

def box22839_0_gram28 : Tree 12 := .close 45 0x85a48451843085a9a5b6a6b580a4a054659398536352853284328271a590a6403210a5b66593a0832153635280216490a6403240a398a095a3546593a08398534253215395439043635280328271435140513250215065405310
private theorem box22839_0_gram28_checked : box22839_0_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram28_run (by decide +kernel)

def box22839_0_gram26 : Tree 12 := .split 8 0xa39898a39541a041a354a15491434351 0 5 (193348314386891) box22839_0_gram27 box22839_0_gram28
private theorem box22839_0_gram26_checked : box22839_0_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram26_run box22839_0_gram26_left_eq box22839_0_gram26_right_eq box22839_0_gram27_checked box22839_0_gram28_checked

def box22839_0_gram22 : Tree 12 := .split 1 0x5310 4 5 (122925278984088) box22839_0_gram23 box22839_0_gram26
private theorem box22839_0_gram22_checked : box22839_0_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram22_run box22839_0_gram22_left_eq box22839_0_gram22_right_eq box22839_0_gram23_checked box22839_0_gram26_checked

def box22839_0_gram20 : Tree 12 := .split 2 0x40519541 0 5 (182539309728336) box22839_0_gram21 box22839_0_gram22
private theorem box22839_0_gram20_checked : box22839_0_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram20_run box22839_0_gram20_left_eq box22839_0_gram20_right_eq box22839_0_gram21_checked box22839_0_gram22_checked

private def box22839_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram19_right.bind (run row22839Orientation.signs 5 0xb3966352a0416540a154))).map Grid.toRows)
private def box22839_0_gram29_run0 : Option (Grid 12) := box22839_0_gram29_run0Rows.map Grid.ofRows
private theorem box22839_0_gram29_run0_eq : (box22839_0_gram19_right.bind (run row22839Orientation.signs 5 0xb3966352a0416540a154)) = box22839_0_gram29_run0 := by decide +kernel

private theorem box22839_0_gram29_run : box22839_0_gram19_right.bind (run row22839Orientation.signs 5 0xb3966352a0416540a154) = box22839_0_gram29_run0 :=
  box22839_0_gram29_run0_eq

private def box22839_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram29_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22839_0_gram29_left : Option (Grid 12) := box22839_0_gram29_leftRows.map Grid.ofRows
private theorem box22839_0_gram29_left_eq : splitChild? row22839Orientation.signs box22839_0_gram29_run0 0 0 0 5 (182539309728336) false = box22839_0_gram29_left := by decide +kernel

private def box22839_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram29_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22839_0_gram29_right : Option (Grid 12) := box22839_0_gram29_rightRows.map Grid.ofRows
private theorem box22839_0_gram29_right_eq : splitChild? row22839Orientation.signs box22839_0_gram29_run0 0 0 0 5 (182539309728336) true = box22839_0_gram29_right := by decide +kernel

private def box22839_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram29_left.bind (run row22839Orientation.signs 27 0xb154a5737532b4603210a79573857532b051a354b154a5739541a0416490954091436052735143514051853143503250215065405310))).map Grid.toRows)
private def box22839_0_gram30_run0 : Option (Grid 12) := box22839_0_gram30_run0Rows.map Grid.ofRows
private theorem box22839_0_gram30_run0_eq : (box22839_0_gram29_left.bind (run row22839Orientation.signs 27 0xb154a5737532b4603210a79573857532b051a354b154a5739541a0416490954091436052735143514051853143503250215065405310)) = box22839_0_gram30_run0 := by decide +kernel

private theorem box22839_0_gram30_run : box22839_0_gram29_left.bind (run row22839Orientation.signs 27 0xb154a5737532b4603210a79573857532b051a354b154a5739541a0416490954091436052735143514051853143503250215065405310) = box22839_0_gram30_run0 :=
  box22839_0_gram30_run0_eq

private def box22839_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram30_run0 0 0 4 5 (146134433287333) false).map Grid.toRows)
private def box22839_0_gram30_left : Option (Grid 12) := box22839_0_gram30_leftRows.map Grid.ofRows
private theorem box22839_0_gram30_left_eq : splitChild? row22839Orientation.signs box22839_0_gram30_run0 0 0 4 5 (146134433287333) false = box22839_0_gram30_left := by decide +kernel

private def box22839_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram30_run0 0 0 4 5 (146134433287333) true).map Grid.toRows)
private def box22839_0_gram30_right : Option (Grid 12) := box22839_0_gram30_rightRows.map Grid.ofRows
private theorem box22839_0_gram30_right_eq : splitChild? row22839Orientation.signs box22839_0_gram30_run0 0 0 4 5 (146134433287333) true = box22839_0_gram30_right := by decide +kernel

private def box22839_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram30_left.bind (run row22839Orientation.signs 26 0xa0b6a6b560b5b095b0a4a083b960b460a640a540a39880a4b054a083b06280958475b265a354a054985343514051954195406540))).map Grid.toRows)
private def box22839_0_gram31_run0 : Option (Grid 12) := box22839_0_gram31_run0Rows.map Grid.ofRows
private theorem box22839_0_gram31_run0_eq : (box22839_0_gram30_left.bind (run row22839Orientation.signs 26 0xa0b6a6b560b5b095b0a4a083b960b460a640a540a39880a4b054a083b06280958475b265a354a054985343514051954195406540)) = box22839_0_gram31_run0 := by decide +kernel

private theorem box22839_0_gram31_run : box22839_0_gram30_left.bind (run row22839Orientation.signs 26 0xa0b6a6b560b5b095b0a4a083b960b460a640a540a39880a4b054a083b06280958475b265a354a054985343514051954195406540) = box22839_0_gram31_run0 :=
  box22839_0_gram31_run0_eq

def box22839_0_gram31 : Tree 12 := .close 26 0xa0b6a6b560b5b095b0a4a083b960b460a640a540a39880a4b054a083b06280958475b265a354a054985343514051954195406540
private theorem box22839_0_gram31_checked : box22839_0_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram31_run (by decide +kernel)

private def box22839_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram30_right.bind (run row22839Orientation.signs 32 0xa0b6b0a6a6b5b095b0a4a083b051b960b460a640a540b175b7a480a4b154a054a083a781b051b460b796a795a09580959754a354b154a154b05498537642845143514251b0519540))).map Grid.toRows)
private def box22839_0_gram32_run0 : Option (Grid 12) := box22839_0_gram32_run0Rows.map Grid.ofRows
private theorem box22839_0_gram32_run0_eq : (box22839_0_gram30_right.bind (run row22839Orientation.signs 32 0xa0b6b0a6a6b5b095b0a4a083b051b960b460a640a540b175b7a480a4b154a054a083a781b051b460b796a795a09580959754a354b154a154b05498537642845143514251b0519540)) = box22839_0_gram32_run0 := by decide +kernel

private def box22839_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram32_run0.bind (run row22839Orientation.signs 4 0xa0b6b0a6a6b5b095))).map Grid.toRows)
private def box22839_0_gram32_run32 : Option (Grid 12) := box22839_0_gram32_run32Rows.map Grid.ofRows
private theorem box22839_0_gram32_run32_eq : (box22839_0_gram32_run0.bind (run row22839Orientation.signs 4 0xa0b6b0a6a6b5b095)) = box22839_0_gram32_run32 := by decide +kernel

private theorem box22839_0_gram32_run : box22839_0_gram30_right.bind (run row22839Orientation.signs 36 0xa0b6b0a6a6b5b095b0a4a083b051b960b460a640a540b175b7a480a4b154a054a083a781b051b460b796a795a09580959754a354b154a154b05498537642845143514251b0519540) = box22839_0_gram32_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0xa0b6b0a6a6b5b095b0a4a083b051b960b460a640a540b175b7a480a4b154a054a083a781b051b460b796a795a09580959754a354b154a154b05498537642845143514251b0519540 box22839_0_gram32_run0_eq (box22839_0_gram32_run32_eq)

def box22839_0_gram32 : Tree 12 := .close 36 0xa0b6b0a6a6b5b095b0a4a083b051b960b460a640a540b175b7a480a4b154a054a083a781b051b460b796a795a09580959754a354b154a154b05498537642845143514251b0519540
private theorem box22839_0_gram32_checked : box22839_0_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram32_run (by decide +kernel)

def box22839_0_gram30 : Tree 12 := .split 27 0xb154a5737532b4603210a79573857532b051a354b154a5739541a0416490954091436052735143514051853143503250215065405310 4 5 (146134433287333) box22839_0_gram31 box22839_0_gram32
private theorem box22839_0_gram30_checked : box22839_0_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram30_run box22839_0_gram30_left_eq box22839_0_gram30_right_eq box22839_0_gram31_checked box22839_0_gram32_checked

private def box22839_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram29_right.bind (run row22839Orientation.signs 9 0xa083a3548093985395414390914343515310))).map Grid.toRows)
private def box22839_0_gram33_run0 : Option (Grid 12) := box22839_0_gram33_run0Rows.map Grid.ofRows
private theorem box22839_0_gram33_run0_eq : (box22839_0_gram29_right.bind (run row22839Orientation.signs 9 0xa083a3548093985395414390914343515310)) = box22839_0_gram33_run0 := by decide +kernel

private theorem box22839_0_gram33_run : box22839_0_gram29_right.bind (run row22839Orientation.signs 9 0xa083a3548093985395414390914343515310) = box22839_0_gram33_run0 :=
  box22839_0_gram33_run0_eq

private def box22839_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram33_run0 0 0 4 5 (146134433287333) false).map Grid.toRows)
private def box22839_0_gram33_left : Option (Grid 12) := box22839_0_gram33_leftRows.map Grid.ofRows
private theorem box22839_0_gram33_left_eq : splitChild? row22839Orientation.signs box22839_0_gram33_run0 0 0 4 5 (146134433287333) false = box22839_0_gram33_left := by decide +kernel

private def box22839_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram33_run0 0 0 4 5 (146134433287333) true).map Grid.toRows)
private def box22839_0_gram33_right : Option (Grid 12) := box22839_0_gram33_rightRows.map Grid.ofRows
private theorem box22839_0_gram33_right_eq : splitChild? row22839Orientation.signs box22839_0_gram33_run0 0 0 4 5 (146134433287333) true = box22839_0_gram33_right := by decide +kernel

private def box22839_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram33_left.bind (run row22839Orientation.signs 32 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593a0836352803282719541a6403240a398a3546593a083985342532153914363529541a0416490439063403240a398a354a1546593425391439043435140519541))).map Grid.toRows)
private def box22839_0_gram34_run0 : Option (Grid 12) := box22839_0_gram34_run0Rows.map Grid.ofRows
private theorem box22839_0_gram34_run0_eq : (box22839_0_gram33_left.bind (run row22839Orientation.signs 32 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593a0836352803282719541a6403240a398a3546593a083985342532153914363529541a0416490439063403240a398a354a1546593425391439043435140519541)) = box22839_0_gram34_run0 := by decide +kernel

private def box22839_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram34_run0.bind (run row22839Orientation.signs 15 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593))).map Grid.toRows)
private def box22839_0_gram34_run32 : Option (Grid 12) := box22839_0_gram34_run32Rows.map Grid.ofRows
private theorem box22839_0_gram34_run32_eq : (box22839_0_gram34_run0.bind (run row22839Orientation.signs 15 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593)) = box22839_0_gram34_run32 := by decide +kernel

private theorem box22839_0_gram34_run : box22839_0_gram33_left.bind (run row22839Orientation.signs 47 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593a0836352803282719541a6403240a398a3546593a083985342532153914363529541a0416490439063403240a398a354a1546593425391439043435140519541) = box22839_0_gram34_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593a0836352803282719541a6403240a398a3546593a083985342532153914363529541a0416490439063403240a398a354a1546593425391439043435140519541 box22839_0_gram34_run0_eq (box22839_0_gram34_run32_eq)

def box22839_0_gram34 : Tree 12 := .close 47 0xa754a573a7537532a78173a8a5b6a6b5a795a354a154a590a640a5b66593a0836352803282719541a6403240a398a3546593a083985342532153914363529541a0416490439063403240a398a354a1546593425391439043435140519541
private theorem box22839_0_gram34_checked : box22839_0_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram34_run (by decide +kernel)

private def box22839_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram33_right.bind (run row22839Orientation.signs 32 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093a083a57398534253b0439043635260428032a7818271735195415341a04164904390a6403240a398b354a354a15465939853425395439143904343514051a590))).map Grid.toRows)
private def box22839_0_gram35_run0 : Option (Grid 12) := box22839_0_gram35_run0Rows.map Grid.ofRows
private theorem box22839_0_gram35_run0_eq : (box22839_0_gram33_right.bind (run row22839Orientation.signs 32 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093a083a57398534253b0439043635260428032a7818271735195415341a04164904390a6403240a398b354a354a15465939853425395439143904343514051a590)) = box22839_0_gram35_run0 := by decide +kernel

private def box22839_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram35_run0.bind (run row22839Orientation.signs 22 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093))).map Grid.toRows)
private def box22839_0_gram35_run32 : Option (Grid 12) := box22839_0_gram35_run32Rows.map Grid.ofRows
private theorem box22839_0_gram35_run32_eq : (box22839_0_gram35_run0.bind (run row22839Orientation.signs 22 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093)) = box22839_0_gram35_run32 := by decide +kernel

private theorem box22839_0_gram35_run : box22839_0_gram33_right.bind (run row22839Orientation.signs 54 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093a083a57398534253b0439043635260428032a7818271735195415341a04164904390a6403240a398b354a354a15465939853425395439143904343514051a590) = box22839_0_gram35_run32 :=
  run_from_eq row22839Orientation.signs 32 22 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093a083a57398534253b0439043635260428032a7818271735195415341a04164904390a6403240a398b354a354a15465939853425395439143904343514051a590 box22839_0_gram35_run0_eq (box22839_0_gram35_run32_eq)

def box22839_0_gram35 : Tree 12 := .close 54 0xa0b6b0a6a6b5b095b0a4a0546593a08363526042b960b460a640a5406340a5b6a6b5b095a354a05465938093a083a57398534253b0439043635260428032a7818271735195415341a04164904390a6403240a398b354a354a15465939853425395439143904343514051a590
private theorem box22839_0_gram35_checked : box22839_0_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram35_run (by decide +kernel)

def box22839_0_gram33 : Tree 12 := .split 9 0xa083a3548093985395414390914343515310 4 5 (146134433287333) box22839_0_gram34 box22839_0_gram35
private theorem box22839_0_gram33_checked : box22839_0_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram33_run box22839_0_gram33_left_eq box22839_0_gram33_right_eq box22839_0_gram34_checked box22839_0_gram35_checked

def box22839_0_gram29 : Tree 12 := .split 5 0xb3966352a0416540a154 0 5 (182539309728336) box22839_0_gram30 box22839_0_gram33
private theorem box22839_0_gram29_checked : box22839_0_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram29_run box22839_0_gram29_left_eq box22839_0_gram29_right_eq box22839_0_gram30_checked box22839_0_gram33_checked

def box22839_0_gram19 : Tree 12 := .split 0 0x0 4 5 (134529856135711) box22839_0_gram20 box22839_0_gram29
private theorem box22839_0_gram19_checked : box22839_0_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram19_run box22839_0_gram19_left_eq box22839_0_gram19_right_eq box22839_0_gram20_checked box22839_0_gram29_checked

def box22839_0_gram17 : Tree 12 := .split 2 0x64904051 0 5 (160921300411226) box22839_0_gram18 box22839_0_gram19
theorem box22839_0_gram17_checked : box22839_0_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram17_run box22839_0_gram17_left_eq box22839_0_gram17_right_eq box22839_0_gram18_checked box22839_0_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
