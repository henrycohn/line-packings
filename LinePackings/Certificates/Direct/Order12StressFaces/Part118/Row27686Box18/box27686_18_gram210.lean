module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram142_right.bind (run row27686Orientation.signs 7 0x437580a35471a03175a3a351a931))).map Grid.toRows)
private def box27686_18_gram210_run0 : Option (Grid 12) := box27686_18_gram210_run0Rows.map Grid.ofRows
private theorem box27686_18_gram210_run0_eq : (box27686_18_gram142_right.bind (run row27686Orientation.signs 7 0x437580a35471a03175a3a351a931)) = box27686_18_gram210_run0 := by decide +kernel

private theorem box27686_18_gram210_run : box27686_18_gram142_right.bind (run row27686Orientation.signs 7 0x437580a35471a03175a3a351a931) = box27686_18_gram210_run0 :=
  box27686_18_gram210_run0_eq

private def box27686_18_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram210_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
private def box27686_18_gram210_left : Option (Grid 12) := box27686_18_gram210_leftRows.map Grid.ofRows
private theorem box27686_18_gram210_left_eq : splitChild? row27686Orientation.signs box27686_18_gram210_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram210_left := by decide +kernel

private def box27686_18_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram210_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
private def box27686_18_gram210_right : Option (Grid 12) := box27686_18_gram210_rightRows.map Grid.ofRows
private theorem box27686_18_gram210_right_eq : splitChild? row27686Orientation.signs box27686_18_gram210_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram210_right := by decide +kernel

private def box27686_18_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram210_left.bind (run row27686Orientation.signs 2 0x954187a3))).map Grid.toRows)
private def box27686_18_gram211_run0 : Option (Grid 12) := box27686_18_gram211_run0Rows.map Grid.ofRows
private theorem box27686_18_gram211_run0_eq : (box27686_18_gram210_left.bind (run row27686Orientation.signs 2 0x954187a3)) = box27686_18_gram211_run0 := by decide +kernel

private theorem box27686_18_gram211_run : box27686_18_gram210_left.bind (run row27686Orientation.signs 2 0x954187a3) = box27686_18_gram211_run0 :=
  box27686_18_gram211_run0_eq

private def box27686_18_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram211_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram211_left : Option (Grid 12) := box27686_18_gram211_leftRows.map Grid.ofRows
private theorem box27686_18_gram211_left_eq : splitChild? row27686Orientation.signs box27686_18_gram211_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram211_left := by decide +kernel

private def box27686_18_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram211_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram211_right : Option (Grid 12) := box27686_18_gram211_rightRows.map Grid.ofRows
private theorem box27686_18_gram211_right_eq : splitChild? row27686Orientation.signs box27686_18_gram211_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram211_right := by decide +kernel

private def box27686_18_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram211_left.bind (run row27686Orientation.signs 21 0x974087939173907398409740907380738471974084a787938493a471a451403198709740437197417031))).map Grid.toRows)
private def box27686_18_gram212_run0 : Option (Grid 12) := box27686_18_gram212_run0Rows.map Grid.ofRows
private theorem box27686_18_gram212_run0_eq : (box27686_18_gram211_left.bind (run row27686Orientation.signs 21 0x974087939173907398409740907380738471974084a787938493a471a451403198709740437197417031)) = box27686_18_gram212_run0 := by decide +kernel

private theorem box27686_18_gram212_run : box27686_18_gram211_left.bind (run row27686Orientation.signs 21 0x974087939173907398409740907380738471974084a787938493a471a451403198709740437197417031) = box27686_18_gram212_run0 :=
  box27686_18_gram212_run0_eq

private def box27686_18_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram212_run0 0 0 1 10 (183729808728583) false).map Grid.toRows)
private def box27686_18_gram212_left : Option (Grid 12) := box27686_18_gram212_leftRows.map Grid.ofRows
private theorem box27686_18_gram212_left_eq : splitChild? row27686Orientation.signs box27686_18_gram212_run0 0 0 1 10 (183729808728583) false = box27686_18_gram212_left := by decide +kernel

private def box27686_18_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram212_run0 0 0 1 10 (183729808728583) true).map Grid.toRows)
private def box27686_18_gram212_right : Option (Grid 12) := box27686_18_gram212_rightRows.map Grid.ofRows
private theorem box27686_18_gram212_right_eq : splitChild? row27686Orientation.signs box27686_18_gram212_run0 0 0 1 10 (183729808728583) true = box27686_18_gram212_right := by decide +kernel

private def box27686_18_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram212_left.bind (run row27686Orientation.signs 16 0xba81b193b398987387a38793a341984084a780a38493807375a1a471a451a031))).map Grid.toRows)
private def box27686_18_gram213_run0 : Option (Grid 12) := box27686_18_gram213_run0Rows.map Grid.ofRows
private theorem box27686_18_gram213_run0_eq : (box27686_18_gram212_left.bind (run row27686Orientation.signs 16 0xba81b193b398987387a38793a341984084a780a38493807375a1a471a451a031)) = box27686_18_gram213_run0 := by decide +kernel

private theorem box27686_18_gram213_run : box27686_18_gram212_left.bind (run row27686Orientation.signs 16 0xba81b193b398987387a38793a341984084a780a38493807375a1a471a451a031) = box27686_18_gram213_run0 :=
  box27686_18_gram213_run0_eq

private def box27686_18_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram213_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram213_left : Option (Grid 12) := box27686_18_gram213_leftRows.map Grid.ofRows
private theorem box27686_18_gram213_left_eq : splitChild? row27686Orientation.signs box27686_18_gram213_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram213_left := by decide +kernel

private def box27686_18_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram213_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram213_right : Option (Grid 12) := box27686_18_gram213_rightRows.map Grid.ofRows
private theorem box27686_18_gram213_right_eq : splitChild? row27686Orientation.signs box27686_18_gram213_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram213_right := by decide +kernel

private def box27686_18_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram213_left.bind (run row27686Orientation.signs 14 0x73a9a9b8a973ba81b198b193a98398739173a341974087a343717031))).map Grid.toRows)
private def box27686_18_gram214_run0 : Option (Grid 12) := box27686_18_gram214_run0Rows.map Grid.ofRows
private theorem box27686_18_gram214_run0_eq : (box27686_18_gram213_left.bind (run row27686Orientation.signs 14 0x73a9a9b8a973ba81b198b193a98398739173a341974087a343717031)) = box27686_18_gram214_run0 := by decide +kernel

private theorem box27686_18_gram214_run : box27686_18_gram213_left.bind (run row27686Orientation.signs 14 0x73a9a9b8a973ba81b198b193a98398739173a341974087a343717031) = box27686_18_gram214_run0 :=
  box27686_18_gram214_run0_eq

def box27686_18_gram214 : Tree 12 := .close 14 0x73a9a9b8a973ba81b198b193a98398739173a341974087a343717031
private theorem box27686_18_gram214_checked : box27686_18_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram214_run (by decide +kernel)

private def box27686_18_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram213_right.bind (run row27686Orientation.signs 32 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3b793a9739873ba81a351b7a8b398b198b37587a375a38793b193ba83a983b7839873b5735371a3519740b7a8b39887a375a38793b78398739073537175317031))).map Grid.toRows)
private def box27686_18_gram215_run0 : Option (Grid 12) := box27686_18_gram215_run0Rows.map Grid.ofRows
private theorem box27686_18_gram215_run0_eq : (box27686_18_gram213_right.bind (run row27686Orientation.signs 32 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3b793a9739873ba81a351b7a8b398b198b37587a375a38793b193ba83a983b7839873b5735371a3519740b7a8b39887a375a38793b78398739073537175317031)) = box27686_18_gram215_run0 := by decide +kernel

private def box27686_18_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram215_run0.bind (run row27686Orientation.signs 12 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3))).map Grid.toRows)
private def box27686_18_gram215_run32 : Option (Grid 12) := box27686_18_gram215_run32Rows.map Grid.ofRows
private theorem box27686_18_gram215_run32_eq : (box27686_18_gram215_run0.bind (run row27686Orientation.signs 12 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3)) = box27686_18_gram215_run32 := by decide +kernel

private theorem box27686_18_gram215_run : box27686_18_gram213_right.bind (run row27686Orientation.signs 44 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3b793a9739873ba81a351b7a8b398b198b37587a375a38793b193ba83a983b7839873b5735371a3519740b7a8b39887a375a38793b78398739073537175317031) = box27686_18_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3b793a9739873ba81a351b7a8b398b198b37587a375a38793b193ba83a983b7839873b5735371a3519740b7a8b39887a375a38793b78398739073537175317031 box27686_18_gram215_run0_eq (box27686_18_gram215_run32_eq)

def box27686_18_gram215 : Tree 12 := .close 44 0xb873b753b3a973a9a9b8a3b8ba9853b7b397b375b7a375a3b793a9739873ba81a351b7a8b398b198b37587a375a38793b193ba83a983b7839873b5735371a3519740b7a8b39887a375a38793b78398739073537175317031
private theorem box27686_18_gram215_checked : box27686_18_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram215_run (by decide +kernel)

def box27686_18_gram213 : Tree 12 := .split 16 0xba81b193b398987387a38793a341984084a780a38493807375a1a471a451a031 3 7 (-18970789882913) box27686_18_gram214 box27686_18_gram215
private theorem box27686_18_gram213_checked : box27686_18_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram213_run box27686_18_gram213_left_eq box27686_18_gram213_right_eq box27686_18_gram214_checked box27686_18_gram215_checked

private def box27686_18_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram212_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram216_run0 : Option (Grid 12) := box27686_18_gram216_run0Rows.map Grid.ofRows
private theorem box27686_18_gram216_run0_eq : (box27686_18_gram212_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram216_run0 := by decide +kernel

private theorem box27686_18_gram216_run : box27686_18_gram212_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram216_run0 :=
  box27686_18_gram216_run0_eq

def box27686_18_gram216 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram216_checked : box27686_18_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram216_run (by decide +kernel)

def box27686_18_gram212 : Tree 12 := .split 21 0x974087939173907398409740907380738471974084a787938493a471a451403198709740437197417031 1 10 (183729808728583) box27686_18_gram213 box27686_18_gram216
private theorem box27686_18_gram212_checked : box27686_18_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram212_run box27686_18_gram212_left_eq box27686_18_gram212_right_eq box27686_18_gram213_checked box27686_18_gram216_checked

private def box27686_18_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram211_right.bind (run row27686Orientation.signs 4 0x4031914343719741))).map Grid.toRows)
private def box27686_18_gram217_run0 : Option (Grid 12) := box27686_18_gram217_run0Rows.map Grid.ofRows
private theorem box27686_18_gram217_run0_eq : (box27686_18_gram211_right.bind (run row27686Orientation.signs 4 0x4031914343719741)) = box27686_18_gram217_run0 := by decide +kernel

private theorem box27686_18_gram217_run : box27686_18_gram211_right.bind (run row27686Orientation.signs 4 0x4031914343719741) = box27686_18_gram217_run0 :=
  box27686_18_gram217_run0_eq

private def box27686_18_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram217_run0 0 0 1 10 (179939258740390) false).map Grid.toRows)
private def box27686_18_gram217_left : Option (Grid 12) := box27686_18_gram217_leftRows.map Grid.ofRows
private theorem box27686_18_gram217_left_eq : splitChild? row27686Orientation.signs box27686_18_gram217_run0 0 0 1 10 (179939258740390) false = box27686_18_gram217_left := by decide +kernel

private def box27686_18_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram217_run0 0 0 1 10 (179939258740390) true).map Grid.toRows)
private def box27686_18_gram217_right : Option (Grid 12) := box27686_18_gram217_rightRows.map Grid.ofRows
private theorem box27686_18_gram217_right_eq : splitChild? row27686Orientation.signs box27686_18_gram217_run0 0 0 1 10 (179939258740390) true = box27686_18_gram217_right := by decide +kernel

private def box27686_18_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram217_left.bind (run row27686Orientation.signs 11 0x984084938471a341981084a780a387a175a1a471a031))).map Grid.toRows)
private def box27686_18_gram218_run0 : Option (Grid 12) := box27686_18_gram218_run0Rows.map Grid.ofRows
private theorem box27686_18_gram218_run0_eq : (box27686_18_gram217_left.bind (run row27686Orientation.signs 11 0x984084938471a341981084a780a387a175a1a471a031)) = box27686_18_gram218_run0 := by decide +kernel

private theorem box27686_18_gram218_run : box27686_18_gram217_left.bind (run row27686Orientation.signs 11 0x984084938471a341981084a780a387a175a1a471a031) = box27686_18_gram218_run0 :=
  box27686_18_gram218_run0_eq

private def box27686_18_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram218_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram218_left : Option (Grid 12) := box27686_18_gram218_leftRows.map Grid.ofRows
private theorem box27686_18_gram218_left_eq : splitChild? row27686Orientation.signs box27686_18_gram218_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram218_left := by decide +kernel

private def box27686_18_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram218_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram218_right : Option (Grid 12) := box27686_18_gram218_rightRows.map Grid.ofRows
private theorem box27686_18_gram218_right_eq : splitChild? row27686Orientation.signs box27686_18_gram218_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram218_right := by decide +kernel

private def box27686_18_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram218_left.bind (run row27686Orientation.signs 32 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a89083a97398738091ba8197409140b1988793b193b78390739740b39887a380a38793a9839783987391739073a341a0414031974087a375a3a073a37143717031))).map Grid.toRows)
private def box27686_18_gram219_run0 : Option (Grid 12) := box27686_18_gram219_run0Rows.map Grid.ofRows
private theorem box27686_18_gram219_run0_eq : (box27686_18_gram218_left.bind (run row27686Orientation.signs 32 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a89083a97398738091ba8197409140b1988793b193b78390739740b39887a380a38793a9839783987391739073a341a0414031974087a375a3a073a37143717031)) = box27686_18_gram219_run0 := by decide +kernel

private def box27686_18_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram219_run0.bind (run row27686Orientation.signs 18 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_18_gram219_run32 : Option (Grid 12) := box27686_18_gram219_run32Rows.map Grid.ofRows
private theorem box27686_18_gram219_run32_eq : (box27686_18_gram219_run0.bind (run row27686Orientation.signs 18 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a8)) = box27686_18_gram219_run32 := by decide +kernel

private theorem box27686_18_gram219_run : box27686_18_gram218_left.bind (run row27686Orientation.signs 50 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a89083a97398738091ba8197409140b1988793b193b78390739740b39887a380a38793a9839783987391739073a341a0414031974087a375a3a073a37143717031) = box27686_18_gram219_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a89083a97398738091ba8197409140b1988793b193b78390739740b39887a380a38793a9839783987391739073a341a0414031974087a375a3a073a37143717031 box27686_18_gram219_run0_eq (box27686_18_gram219_run32_eq)

def box27686_18_gram219 : Tree 12 := .close 50 0x817487a3849398b181b9b197b1a5917497a3b783b5738173a341a4909140b3a9a9b8b7a89083a97398738091ba8197409140b1988793b193b78390739740b39887a380a38793a9839783987391739073a341a0414031974087a375a3a073a37143717031
private theorem box27686_18_gram219_checked : box27686_18_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram219_run (by decide +kernel)

private def box27686_18_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram218_right.bind (run row27686Orientation.signs 16 0xb7a8b3988793b7839873ba8197408793b193b398987391739073974087a37031))).map Grid.toRows)
private def box27686_18_gram220_run0 : Option (Grid 12) := box27686_18_gram220_run0Rows.map Grid.ofRows
private theorem box27686_18_gram220_run0_eq : (box27686_18_gram218_right.bind (run row27686Orientation.signs 16 0xb7a8b3988793b7839873ba8197408793b193b398987391739073974087a37031)) = box27686_18_gram220_run0 := by decide +kernel

private theorem box27686_18_gram220_run : box27686_18_gram218_right.bind (run row27686Orientation.signs 16 0xb7a8b3988793b7839873ba8197408793b193b398987391739073974087a37031) = box27686_18_gram220_run0 :=
  box27686_18_gram220_run0_eq

private def box27686_18_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram220_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram220_left : Option (Grid 12) := box27686_18_gram220_leftRows.map Grid.ofRows
private theorem box27686_18_gram220_left_eq : splitChild? row27686Orientation.signs box27686_18_gram220_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram220_left := by decide +kernel

private def box27686_18_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram220_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram220_right : Option (Grid 12) := box27686_18_gram220_rightRows.map Grid.ofRows
private theorem box27686_18_gram220_right_eq : splitChild? row27686Orientation.signs box27686_18_gram220_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram220_right := by decide +kernel

private def box27686_18_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram220_left.bind (run row27686Orientation.signs 32 0x753175b953b9b5a9b3a9a9b895b8b7a8ba98b375b5738573ba81b78185b995b8b19881a787939783a9739873b57395738573917385719740b7a887a375a3a983ba73907375a1a37153717031))).map Grid.toRows)
private def box27686_18_gram221_run0 : Option (Grid 12) := box27686_18_gram221_run0Rows.map Grid.ofRows
private theorem box27686_18_gram221_run0_eq : (box27686_18_gram220_left.bind (run row27686Orientation.signs 32 0x753175b953b9b5a9b3a9a9b895b8b7a8ba98b375b5738573ba81b78185b995b8b19881a787939783a9739873b57395738573917385719740b7a887a375a3a983ba73907375a1a37153717031)) = box27686_18_gram221_run0 := by decide +kernel

private def box27686_18_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram221_run0.bind (run row27686Orientation.signs 6 0x753175b953b9b5a9b3a9a9b8))).map Grid.toRows)
private def box27686_18_gram221_run32 : Option (Grid 12) := box27686_18_gram221_run32Rows.map Grid.ofRows
private theorem box27686_18_gram221_run32_eq : (box27686_18_gram221_run0.bind (run row27686Orientation.signs 6 0x753175b953b9b5a9b3a9a9b8)) = box27686_18_gram221_run32 := by decide +kernel

private theorem box27686_18_gram221_run : box27686_18_gram220_left.bind (run row27686Orientation.signs 38 0x753175b953b9b5a9b3a9a9b895b8b7a8ba98b375b5738573ba81b78185b995b8b19881a787939783a9739873b57395738573917385719740b7a887a375a3a983ba73907375a1a37153717031) = box27686_18_gram221_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x753175b953b9b5a9b3a9a9b895b8b7a8ba98b375b5738573ba81b78185b995b8b19881a787939783a9739873b57395738573917385719740b7a887a375a3a983ba73907375a1a37153717031 box27686_18_gram221_run0_eq (box27686_18_gram221_run32_eq)

def box27686_18_gram221 : Tree 12 := .close 38 0x753175b953b9b5a9b3a9a9b895b8b7a8ba98b375b5738573ba81b78185b995b8b19881a787939783a9739873b57395738573917385719740b7a887a375a3a983ba73907375a1a37153717031
private theorem box27686_18_gram221_checked : box27686_18_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram221_run (by decide +kernel)

private def box27686_18_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram220_right.bind (run row27686Orientation.signs 28 0xb265b573b2735273b753b781b3a9a9b8b7a8b19875a38793a973987391738173ba81537132709740b198b193a9839173907375a1a3717031))).map Grid.toRows)
private def box27686_18_gram222_run0 : Option (Grid 12) := box27686_18_gram222_run0Rows.map Grid.ofRows
private theorem box27686_18_gram222_run0_eq : (box27686_18_gram220_right.bind (run row27686Orientation.signs 28 0xb265b573b2735273b753b781b3a9a9b8b7a8b19875a38793a973987391738173ba81537132709740b198b193a9839173907375a1a3717031)) = box27686_18_gram222_run0 := by decide +kernel

private theorem box27686_18_gram222_run : box27686_18_gram220_right.bind (run row27686Orientation.signs 28 0xb265b573b2735273b753b781b3a9a9b8b7a8b19875a38793a973987391738173ba81537132709740b198b193a9839173907375a1a3717031) = box27686_18_gram222_run0 :=
  box27686_18_gram222_run0_eq

def box27686_18_gram222 : Tree 12 := .close 28 0xb265b573b2735273b753b781b3a9a9b8b7a8b19875a38793a973987391738173ba81537132709740b198b193a9839173907375a1a3717031
private theorem box27686_18_gram222_checked : box27686_18_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram222_run (by decide +kernel)

def box27686_18_gram220 : Tree 12 := .split 16 0xb7a8b3988793b7839873ba8197408793b193b398987391739073974087a37031 1 7 (-126806222895173) box27686_18_gram221 box27686_18_gram222
private theorem box27686_18_gram220_checked : box27686_18_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram220_run box27686_18_gram220_left_eq box27686_18_gram220_right_eq box27686_18_gram221_checked box27686_18_gram222_checked

def box27686_18_gram218 : Tree 12 := .split 11 0x984084938471a341981084a780a387a175a1a471a031 3 7 (-18970789882913) box27686_18_gram219 box27686_18_gram220
private theorem box27686_18_gram218_checked : box27686_18_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram218_run box27686_18_gram218_left_eq box27686_18_gram218_right_eq box27686_18_gram219_checked box27686_18_gram220_checked

private def box27686_18_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram217_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram223_run0 : Option (Grid 12) := box27686_18_gram223_run0Rows.map Grid.ofRows
private theorem box27686_18_gram223_run0_eq : (box27686_18_gram217_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram223_run0 := by decide +kernel

private theorem box27686_18_gram223_run : box27686_18_gram217_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram223_run0 :=
  box27686_18_gram223_run0_eq

def box27686_18_gram223 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram223_checked : box27686_18_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram223_run (by decide +kernel)

def box27686_18_gram217 : Tree 12 := .split 4 0x4031914343719741 1 10 (179939258740390) box27686_18_gram218 box27686_18_gram223
private theorem box27686_18_gram217_checked : box27686_18_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram217_run box27686_18_gram217_left_eq box27686_18_gram217_right_eq box27686_18_gram218_checked box27686_18_gram223_checked

def box27686_18_gram211 : Tree 12 := .split 2 0x954187a3 1 7 (-138304980232202) box27686_18_gram212 box27686_18_gram217
private theorem box27686_18_gram211_checked : box27686_18_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram210_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram211_run box27686_18_gram211_left_eq box27686_18_gram211_right_eq box27686_18_gram212_checked box27686_18_gram217_checked

private def box27686_18_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram210_right.bind (run row27686Orientation.signs 3 0x954187a375a3))).map Grid.toRows)
private def box27686_18_gram224_run0 : Option (Grid 12) := box27686_18_gram224_run0Rows.map Grid.ofRows
private theorem box27686_18_gram224_run0_eq : (box27686_18_gram210_right.bind (run row27686Orientation.signs 3 0x954187a375a3)) = box27686_18_gram224_run0 := by decide +kernel

private theorem box27686_18_gram224_run : box27686_18_gram210_right.bind (run row27686Orientation.signs 3 0x954187a375a3) = box27686_18_gram224_run0 :=
  box27686_18_gram224_run0_eq

private def box27686_18_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram224_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram224_left : Option (Grid 12) := box27686_18_gram224_leftRows.map Grid.ofRows
private theorem box27686_18_gram224_left_eq : splitChild? row27686Orientation.signs box27686_18_gram224_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram224_left := by decide +kernel

private def box27686_18_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram224_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram224_right : Option (Grid 12) := box27686_18_gram224_rightRows.map Grid.ofRows
private theorem box27686_18_gram224_right_eq : splitChild? row27686Orientation.signs box27686_18_gram224_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram224_right := by decide +kernel

private def box27686_18_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram224_left.bind (run row27686Orientation.signs 32 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793a983b783a9739873537173514031a9409840974084a7a475a375437587a375a380a387938493a0739073a451a351403198709740437554715371974175317031))).map Grid.toRows)
private def box27686_18_gram225_run0 : Option (Grid 12) := box27686_18_gram225_run0Rows.map Grid.ofRows
private theorem box27686_18_gram225_run0_eq : (box27686_18_gram224_left.bind (run row27686Orientation.signs 32 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793a983b783a9739873537173514031a9409840974084a7a475a375437587a375a380a387938493a0739073a451a351403198709740437554715371974175317031)) = box27686_18_gram225_run0 := by decide +kernel

private def box27686_18_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram225_run0.bind (run row27686Orientation.signs 25 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793))).map Grid.toRows)
private def box27686_18_gram225_run32 : Option (Grid 12) := box27686_18_gram225_run32Rows.map Grid.ofRows
private theorem box27686_18_gram225_run32_eq : (box27686_18_gram225_run0.bind (run row27686Orientation.signs 25 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793)) = box27686_18_gram225_run32 := by decide +kernel

private theorem box27686_18_gram225_run : box27686_18_gram224_left.bind (run row27686Orientation.signs 57 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793a983b783a9739873537173514031a9409840974084a7a475a375437587a375a380a387938493a0739073a451a351403198709740437554715371974175317031) = box27686_18_gram225_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793a983b783a9739873537173514031a9409840974084a7a475a375437587a375a380a387938493a0739073a451a351403198709740437554715371974175317031 box27686_18_gram225_run0_eq (box27686_18_gram225_run32_eq)

def box27686_18_gram225 : Tree 12 := .close 57 0x539195715371975195b895a785a77194917497a387a375a3a9839873b57385739173a3519740b3a9b398a37597a387a38793a983b783a9739873537173514031a9409840974084a7a475a375437587a375a380a387938493a0739073a451a351403198709740437554715371974175317031
private theorem box27686_18_gram225_checked : box27686_18_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram225_run (by decide +kernel)

private def box27686_18_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram224_right.bind (run row27686Orientation.signs 5 0x40315073437197417031))).map Grid.toRows)
private def box27686_18_gram226_run0 : Option (Grid 12) := box27686_18_gram226_run0Rows.map Grid.ofRows
private theorem box27686_18_gram226_run0_eq : (box27686_18_gram224_right.bind (run row27686Orientation.signs 5 0x40315073437197417031)) = box27686_18_gram226_run0 := by decide +kernel

private theorem box27686_18_gram226_run : box27686_18_gram224_right.bind (run row27686Orientation.signs 5 0x40315073437197417031) = box27686_18_gram226_run0 :=
  box27686_18_gram226_run0_eq

private def box27686_18_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram226_run0 0 0 1 10 (180988058334694) false).map Grid.toRows)
private def box27686_18_gram226_left : Option (Grid 12) := box27686_18_gram226_leftRows.map Grid.ofRows
private theorem box27686_18_gram226_left_eq : splitChild? row27686Orientation.signs box27686_18_gram226_run0 0 0 1 10 (180988058334694) false = box27686_18_gram226_left := by decide +kernel

private def box27686_18_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram226_run0 0 0 1 10 (180988058334694) true).map Grid.toRows)
private def box27686_18_gram226_right : Option (Grid 12) := box27686_18_gram226_rightRows.map Grid.ofRows
private theorem box27686_18_gram226_right_eq : splitChild? row27686Orientation.signs box27686_18_gram226_run0 0 0 1 10 (180988058334694) true = box27686_18_gram226_right := by decide +kernel

private def box27686_18_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram226_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a031))).map Grid.toRows)
private def box27686_18_gram227_run0 : Option (Grid 12) := box27686_18_gram227_run0Rows.map Grid.ofRows
private theorem box27686_18_gram227_run0_eq : (box27686_18_gram226_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a031)) = box27686_18_gram227_run0 := by decide +kernel

private theorem box27686_18_gram227_run : box27686_18_gram226_left.bind (run row27686Orientation.signs 6 0x98a3a94087a1a471a051a031) = box27686_18_gram227_run0 :=
  box27686_18_gram227_run0_eq

private def box27686_18_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram227_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram227_left : Option (Grid 12) := box27686_18_gram227_leftRows.map Grid.ofRows
private theorem box27686_18_gram227_left_eq : splitChild? row27686Orientation.signs box27686_18_gram227_run0 0 0 3 7 (4846927394696) false = box27686_18_gram227_left := by decide +kernel

private def box27686_18_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram227_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram227_right : Option (Grid 12) := box27686_18_gram227_rightRows.map Grid.ofRows
private theorem box27686_18_gram227_right_eq : splitChild? row27686Orientation.signs box27686_18_gram227_run0 0 0 3 7 (4846927394696) true = box27686_18_gram227_right := by decide +kernel

private def box27686_18_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram227_left.bind (run row27686Orientation.signs 20 0xb783b3988793987398408073847184a787a375a38793a34140319840974084a787a3849343717031))).map Grid.toRows)
private def box27686_18_gram228_run0 : Option (Grid 12) := box27686_18_gram228_run0Rows.map Grid.ofRows
private theorem box27686_18_gram228_run0_eq : (box27686_18_gram227_left.bind (run row27686Orientation.signs 20 0xb783b3988793987398408073847184a787a375a38793a34140319840974084a787a3849343717031)) = box27686_18_gram228_run0 := by decide +kernel

private theorem box27686_18_gram228_run : box27686_18_gram227_left.bind (run row27686Orientation.signs 20 0xb783b3988793987398408073847184a787a375a38793a34140319840974084a787a3849343717031) = box27686_18_gram228_run0 :=
  box27686_18_gram228_run0_eq

private def box27686_18_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram228_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram228_left : Option (Grid 12) := box27686_18_gram228_leftRows.map Grid.ofRows
private theorem box27686_18_gram228_left_eq : splitChild? row27686Orientation.signs box27686_18_gram228_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram228_left := by decide +kernel

private def box27686_18_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram228_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram228_right : Option (Grid 12) := box27686_18_gram228_rightRows.map Grid.ofRows
private theorem box27686_18_gram228_right_eq : splitChild? row27686Orientation.signs box27686_18_gram228_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram228_right := by decide +kernel

private def box27686_18_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram228_left.bind (run row27686Orientation.signs 32 0x95b8987395738573875385b995b8b59887a375a39873b573957385738571a3519740b7a8b39887a375a38793987390735371a3514031974087a375a39073a3715371437175317031))).map Grid.toRows)
private def box27686_18_gram229_run0 : Option (Grid 12) := box27686_18_gram229_run0Rows.map Grid.ofRows
private theorem box27686_18_gram229_run0_eq : (box27686_18_gram228_left.bind (run row27686Orientation.signs 32 0x95b8987395738573875385b995b8b59887a375a39873b573957385738571a3519740b7a8b39887a375a38793987390735371a3514031974087a375a39073a3715371437175317031)) = box27686_18_gram229_run0 := by decide +kernel

private def box27686_18_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram229_run0.bind (run row27686Orientation.signs 4 0x95b8987395738573))).map Grid.toRows)
private def box27686_18_gram229_run32 : Option (Grid 12) := box27686_18_gram229_run32Rows.map Grid.ofRows
private theorem box27686_18_gram229_run32_eq : (box27686_18_gram229_run0.bind (run row27686Orientation.signs 4 0x95b8987395738573)) = box27686_18_gram229_run32 := by decide +kernel

private theorem box27686_18_gram229_run : box27686_18_gram228_left.bind (run row27686Orientation.signs 36 0x95b8987395738573875385b995b8b59887a375a39873b573957385738571a3519740b7a8b39887a375a38793987390735371a3514031974087a375a39073a3715371437175317031) = box27686_18_gram229_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x95b8987395738573875385b995b8b59887a375a39873b573957385738571a3519740b7a8b39887a375a38793987390735371a3514031974087a375a39073a3715371437175317031 box27686_18_gram229_run0_eq (box27686_18_gram229_run32_eq)

def box27686_18_gram229 : Tree 12 := .close 36 0x95b8987395738573875385b995b8b59887a375a39873b573957385738571a3519740b7a8b39887a375a38793987390735371a3514031974087a375a39073a3715371437175317031
private theorem box27686_18_gram229_checked : box27686_18_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram229_run (by decide +kernel)

private def box27686_18_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram228_right.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a97398735273917381733270974087a3907375a1a3717031))).map Grid.toRows)
private def box27686_18_gram230_run0 : Option (Grid 12) := box27686_18_gram230_run0Rows.map Grid.ofRows
private theorem box27686_18_gram230_run0_eq : (box27686_18_gram228_right.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a97398735273917381733270974087a3907375a1a3717031)) = box27686_18_gram230_run0 := by decide +kernel

private theorem box27686_18_gram230_run : box27686_18_gram228_right.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a97398735273917381733270974087a3907375a1a3717031) = box27686_18_gram230_run0 :=
  box27686_18_gram230_run0_eq

def box27686_18_gram230 : Tree 12 := .close 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b398a97398735273917381733270974087a3907375a1a3717031
private theorem box27686_18_gram230_checked : box27686_18_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram230_run (by decide +kernel)

def box27686_18_gram228 : Tree 12 := .split 20 0xb783b3988793987398408073847184a787a375a38793a34140319840974084a787a3849343717031 1 7 (-126806222895173) box27686_18_gram229 box27686_18_gram230
private theorem box27686_18_gram228_checked : box27686_18_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram228_run box27686_18_gram228_left_eq box27686_18_gram228_right_eq box27686_18_gram229_checked box27686_18_gram230_checked

private def box27686_18_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram227_right.bind (run row27686Orientation.signs 14 0x984090738073847184a787939840974084a787a38493807343717031))).map Grid.toRows)
private def box27686_18_gram231_run0 : Option (Grid 12) := box27686_18_gram231_run0Rows.map Grid.ofRows
private theorem box27686_18_gram231_run0_eq : (box27686_18_gram227_right.bind (run row27686Orientation.signs 14 0x984090738073847184a787939840974084a787a38493807343717031)) = box27686_18_gram231_run0 := by decide +kernel

private theorem box27686_18_gram231_run : box27686_18_gram227_right.bind (run row27686Orientation.signs 14 0x984090738073847184a787939840974084a787a38493807343717031) = box27686_18_gram231_run0 :=
  box27686_18_gram231_run0_eq

private def box27686_18_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram231_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram231_left : Option (Grid 12) := box27686_18_gram231_leftRows.map Grid.ofRows
private theorem box27686_18_gram231_left_eq : splitChild? row27686Orientation.signs box27686_18_gram231_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram231_left := by decide +kernel

private def box27686_18_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram231_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram231_right : Option (Grid 12) := box27686_18_gram231_rightRows.map Grid.ofRows
private theorem box27686_18_gram231_right_eq : splitChild? row27686Orientation.signs box27686_18_gram231_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram231_right := by decide +kernel

private def box27686_18_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram231_left.bind (run row27686Orientation.signs 25 0x85b995b885a775a387939873b57395738573a3519740b7a8b39887a375a38793b7839873a341403197405371437175317031))).map Grid.toRows)
private def box27686_18_gram232_run0 : Option (Grid 12) := box27686_18_gram232_run0Rows.map Grid.ofRows
private theorem box27686_18_gram232_run0_eq : (box27686_18_gram231_left.bind (run row27686Orientation.signs 25 0x85b995b885a775a387939873b57395738573a3519740b7a8b39887a375a38793b7839873a341403197405371437175317031)) = box27686_18_gram232_run0 := by decide +kernel

private theorem box27686_18_gram232_run : box27686_18_gram231_left.bind (run row27686Orientation.signs 25 0x85b995b885a775a387939873b57395738573a3519740b7a8b39887a375a38793b7839873a341403197405371437175317031) = box27686_18_gram232_run0 :=
  box27686_18_gram232_run0_eq

def box27686_18_gram232 : Tree 12 := .close 25 0x85b995b885a775a387939873b57395738573a3519740b7a8b39887a375a38793b7839873a341403197405371437175317031
private theorem box27686_18_gram232_checked : box27686_18_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram232_run (by decide +kernel)

private def box27686_18_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram231_right.bind (run row27686Orientation.signs 32 0xa531a3b9b375b7a3ba93b793a973ba819740b198b375b193b783b7a8b39875a387938193ba8398739073537197409140b39887a375a3a98398739073a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram233_run0 : Option (Grid 12) := box27686_18_gram233_run0Rows.map Grid.ofRows
private theorem box27686_18_gram233_run0_eq : (box27686_18_gram231_right.bind (run row27686Orientation.signs 32 0xa531a3b9b375b7a3ba93b793a973ba819740b198b375b193b783b7a8b39875a387938193ba8398739073537197409140b39887a375a3a98398739073a3414031974087a39143a471a37143717031)) = box27686_18_gram233_run0 := by decide +kernel

private def box27686_18_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram233_run0.bind (run row27686Orientation.signs 7 0xa531a3b9b375b7a3ba93b793a973))).map Grid.toRows)
private def box27686_18_gram233_run32 : Option (Grid 12) := box27686_18_gram233_run32Rows.map Grid.ofRows
private theorem box27686_18_gram233_run32_eq : (box27686_18_gram233_run0.bind (run row27686Orientation.signs 7 0xa531a3b9b375b7a3ba93b793a973)) = box27686_18_gram233_run32 := by decide +kernel

private theorem box27686_18_gram233_run : box27686_18_gram231_right.bind (run row27686Orientation.signs 39 0xa531a3b9b375b7a3ba93b793a973ba819740b198b375b193b783b7a8b39875a387938193ba8398739073537197409140b39887a375a3a98398739073a3414031974087a39143a471a37143717031) = box27686_18_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa531a3b9b375b7a3ba93b793a973ba819740b198b375b193b783b7a8b39875a387938193ba8398739073537197409140b39887a375a3a98398739073a3414031974087a39143a471a37143717031 box27686_18_gram233_run0_eq (box27686_18_gram233_run32_eq)

def box27686_18_gram233 : Tree 12 := .close 39 0xa531a3b9b375b7a3ba93b793a973ba819740b198b375b193b783b7a8b39875a387938193ba8398739073537197409140b39887a375a3a98398739073a3414031974087a39143a471a37143717031
private theorem box27686_18_gram233_checked : box27686_18_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram233_run (by decide +kernel)

def box27686_18_gram231 : Tree 12 := .split 14 0x984090738073847184a787939840974084a787a38493807343717031 1 7 (-126806222895173) box27686_18_gram232 box27686_18_gram233
private theorem box27686_18_gram231_checked : box27686_18_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram231_run box27686_18_gram231_left_eq box27686_18_gram231_right_eq box27686_18_gram232_checked box27686_18_gram233_checked

def box27686_18_gram227 : Tree 12 := .split 6 0x98a3a94087a1a471a051a031 3 7 (4846927394696) box27686_18_gram228 box27686_18_gram231
private theorem box27686_18_gram227_checked : box27686_18_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram227_run box27686_18_gram227_left_eq box27686_18_gram227_right_eq box27686_18_gram228_checked box27686_18_gram231_checked

private def box27686_18_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram226_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram234_run0 : Option (Grid 12) := box27686_18_gram234_run0Rows.map Grid.ofRows
private theorem box27686_18_gram234_run0_eq : (box27686_18_gram226_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram234_run0 := by decide +kernel

private theorem box27686_18_gram234_run : box27686_18_gram226_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram234_run0 :=
  box27686_18_gram234_run0_eq

def box27686_18_gram234 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram234_checked : box27686_18_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram226_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram234_run (by decide +kernel)

def box27686_18_gram226 : Tree 12 := .split 5 0x40315073437197417031 1 10 (180988058334694) box27686_18_gram227 box27686_18_gram234
private theorem box27686_18_gram226_checked : box27686_18_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram226_run box27686_18_gram226_left_eq box27686_18_gram226_right_eq box27686_18_gram227_checked box27686_18_gram234_checked

def box27686_18_gram224 : Tree 12 := .split 3 0x954187a375a3 1 7 (-138304980232202) box27686_18_gram225 box27686_18_gram226
private theorem box27686_18_gram224_checked : box27686_18_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram224_run box27686_18_gram224_left_eq box27686_18_gram224_right_eq box27686_18_gram225_checked box27686_18_gram226_checked

def box27686_18_gram210 : Tree 12 := .split 7 0x437580a35471a03175a3a351a931 3 7 (-7061931244108) box27686_18_gram211 box27686_18_gram224
theorem box27686_18_gram210_checked : box27686_18_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram210_run box27686_18_gram210_left_eq box27686_18_gram210_right_eq box27686_18_gram211_checked box27686_18_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
