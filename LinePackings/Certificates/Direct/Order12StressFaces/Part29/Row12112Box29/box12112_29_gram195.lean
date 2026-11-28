module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram195_run : box12112_29_gram193_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram193_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram193_right

private def box12112_29_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram193_right 0 0 2 8 (-174543581336465) false).map Grid.toRows)
private def box12112_29_gram195_left : Option (Grid 12) := box12112_29_gram195_leftRows.map Grid.ofRows
private theorem box12112_29_gram195_left_eq : splitChild? row12112Orientation.signs box12112_29_gram193_right 0 0 2 8 (-174543581336465) false = box12112_29_gram195_left := by decide +kernel

private def box12112_29_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram193_right 0 0 2 8 (-174543581336465) true).map Grid.toRows)
private def box12112_29_gram195_right : Option (Grid 12) := box12112_29_gram195_rightRows.map Grid.ofRows
private theorem box12112_29_gram195_right_eq : splitChild? row12112Orientation.signs box12112_29_gram193_right 0 0 2 8 (-174543581336465) true = box12112_29_gram195_right := by decide +kernel

private def box12112_29_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram195_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_29_gram196_run0 : Option (Grid 12) := box12112_29_gram196_run0Rows.map Grid.ofRows
private theorem box12112_29_gram196_run0_eq : (box12112_29_gram195_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_29_gram196_run0 := by decide +kernel

private theorem box12112_29_gram196_run : box12112_29_gram195_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_29_gram196_run0 :=
  box12112_29_gram196_run0_eq

def box12112_29_gram196 : Tree 12 := .close 1 0x8120
private theorem box12112_29_gram196_checked : box12112_29_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram195_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram196_run (by decide +kernel)

private def box12112_29_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram195_right.bind (run row12112Orientation.signs 32 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263506265328032703260327580328021305120803270323280b38772857283b8638032758032805062a05265328032703260323280b3879586b8635082b3728032))).map Grid.toRows)
private def box12112_29_gram197_run0 : Option (Grid 12) := box12112_29_gram197_run0Rows.map Grid.ofRows
private theorem box12112_29_gram197_run0_eq : (box12112_29_gram195_right.bind (run row12112Orientation.signs 32 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263506265328032703260327580328021305120803270323280b38772857283b8638032758032805062a05265328032703260323280b3879586b8635082b3728032)) = box12112_29_gram197_run0 := by decide +kernel

private def box12112_29_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram197_run0.bind (run row12112Orientation.signs 32 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263))).map Grid.toRows)
private def box12112_29_gram197_run32 : Option (Grid 12) := box12112_29_gram197_run32Rows.map Grid.ofRows
private theorem box12112_29_gram197_run32_eq : (box12112_29_gram197_run0.bind (run row12112Orientation.signs 32 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263)) = box12112_29_gram197_run32 := by decide +kernel

private def box12112_29_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram197_run32.bind (run row12112Orientation.signs 1 0x9065))).map Grid.toRows)
private def box12112_29_gram197_run64 : Option (Grid 12) := box12112_29_gram197_run64Rows.map Grid.ofRows
private theorem box12112_29_gram197_run64_eq : (box12112_29_gram197_run32.bind (run row12112Orientation.signs 1 0x9065)) = box12112_29_gram197_run64 := by decide +kernel

private theorem box12112_29_gram197_run : box12112_29_gram195_right.bind (run row12112Orientation.signs 65 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263506265328032703260327580328021305120803270323280b38772857283b8638032758032805062a05265328032703260323280b3879586b8635082b3728032) = box12112_29_gram197_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263506265328032703260327580328021305120803270323280b38772857283b8638032758032805062a05265328032703260323280b3879586b8635082b3728032 box12112_29_gram197_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263 box12112_29_gram197_run32_eq (box12112_29_gram197_run64_eq))

private def box12112_29_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram197_run64 0 0 2 3 (35515911300734) false).map Grid.toRows)
private def box12112_29_gram197_left : Option (Grid 12) := box12112_29_gram197_leftRows.map Grid.ofRows
private theorem box12112_29_gram197_left_eq : splitChild? row12112Orientation.signs box12112_29_gram197_run64 0 0 2 3 (35515911300734) false = box12112_29_gram197_left := by decide +kernel

private def box12112_29_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram197_run64 0 0 2 3 (35515911300734) true).map Grid.toRows)
private def box12112_29_gram197_right : Option (Grid 12) := box12112_29_gram197_rightRows.map Grid.ofRows
private theorem box12112_29_gram197_right_eq : splitChild? row12112Orientation.signs box12112_29_gram197_run64 0 0 2 3 (35515911300734) true = box12112_29_gram197_right := by decide +kernel

private def box12112_29_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram197_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286a2857285a8759065a194758372838673b2635163b0635382b082b872b372a1729172506260527632653271326132513280327032603292719071a051a7212130))).map Grid.toRows)
private def box12112_29_gram198_run0 : Option (Grid 12) := box12112_29_gram198_run0Rows.map Grid.ofRows
private theorem box12112_29_gram198_run0_eq : (box12112_29_gram197_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286a2857285a8759065a194758372838673b2635163b0635382b082b872b372a1729172506260527632653271326132513280327032603292719071a051a7212130)) = box12112_29_gram198_run0 := by decide +kernel

private def box12112_29_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram198_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286))).map Grid.toRows)
private def box12112_29_gram198_run32 : Option (Grid 12) := box12112_29_gram198_run32Rows.map Grid.ofRows
private theorem box12112_29_gram198_run32_eq : (box12112_29_gram198_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286)) = box12112_29_gram198_run32 := by decide +kernel

private def box12112_29_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram198_run32.bind (run row12112Orientation.signs 9 0xb1a5a194b5a3b563a1635163a653b372b132))).map Grid.toRows)
private def box12112_29_gram198_run64 : Option (Grid 12) := box12112_29_gram198_run64Rows.map Grid.ofRows
private theorem box12112_29_gram198_run64_eq : (box12112_29_gram198_run32.bind (run row12112Orientation.signs 9 0xb1a5a194b5a3b563a1635163a653b372b132)) = box12112_29_gram198_run64 := by decide +kernel

private theorem box12112_29_gram198_run : box12112_29_gram197_left.bind (run row12112Orientation.signs 73 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286a2857285a8759065a194758372838673b2635163b0635382b082b872b372a1729172506260527632653271326132513280327032603292719071a051a7212130) = box12112_29_gram198_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286a2857285a8759065a194758372838673b2635163b0635382b082b872b372a1729172506260527632653271326132513280327032603292719071a051a7212130 box12112_29_gram198_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286 box12112_29_gram198_run32_eq (box12112_29_gram198_run64_eq))

def box12112_29_gram198 : Tree 12 := .close 73 0xb1a5a194b5a3b563a1635163a653b372b132a941a321a980a850a150a0b8a3b76197a28572859065a194b2635163b063b872b372917276327532653271329071a051a941a7219580a850a350a0b861979286a2857285a8759065a194758372838673b2635163b0635382b082b872b372a1729172506260527632653271326132513280327032603292719071a051a7212130
private theorem box12112_29_gram198_checked : box12112_29_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram198_run (by decide +kernel)

private def box12112_29_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram197_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram199_run0 : Option (Grid 12) := box12112_29_gram199_run0Rows.map Grid.ofRows
private theorem box12112_29_gram199_run0_eq : (box12112_29_gram197_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram199_run0 := by decide +kernel

private theorem box12112_29_gram199_run : box12112_29_gram197_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram199_run0 :=
  box12112_29_gram199_run0_eq

def box12112_29_gram199 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram199_checked : box12112_29_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram197_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram199_run (by decide +kernel)

def box12112_29_gram197 : Tree 12 := .split 65 0x9065a194b263b387b87272857283b2635163b37275803280b263b372a1728032703272857283b863b263b372b263b372758032809286a2857285a87572838673b263506265328032703260327580328021305120803270323280b38772857283b8638032758032805062a05265328032703260323280b3879586b8635082b3728032 2 3 (35515911300734) box12112_29_gram198 box12112_29_gram199
private theorem box12112_29_gram197_checked : box12112_29_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram197_run box12112_29_gram197_left_eq box12112_29_gram197_right_eq box12112_29_gram198_checked box12112_29_gram199_checked

def box12112_29_gram195 : Tree 12 := .split 0 0x0 2 8 (-174543581336465) box12112_29_gram196 box12112_29_gram197
theorem box12112_29_gram195_checked : box12112_29_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram193_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram195_run box12112_29_gram195_left_eq box12112_29_gram195_right_eq box12112_29_gram196_checked box12112_29_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
