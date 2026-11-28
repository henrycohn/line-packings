module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07.Bounds

/-! # Gram checks for row 22839 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram36_right.bind (run row22839Orientation.signs 4 0x5042425391434375))).map Grid.toRows)
private def box22839_7_gram72_run0 : Option (Grid 12) := box22839_7_gram72_run0Rows.map Grid.ofRows
private theorem box22839_7_gram72_run0_eq : (box22839_7_gram36_right.bind (run row22839Orientation.signs 4 0x5042425391434375)) = box22839_7_gram72_run0 := by decide +kernel

private theorem box22839_7_gram72_run : box22839_7_gram36_right.bind (run row22839Orientation.signs 4 0x5042425391434375) = box22839_7_gram72_run0 :=
  box22839_7_gram72_run0_eq

private def box22839_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram72_run0 0 0 0 5 (165973325073399) false).map Grid.toRows)
private def box22839_7_gram72_left : Option (Grid 12) := box22839_7_gram72_leftRows.map Grid.ofRows
private theorem box22839_7_gram72_left_eq : splitChild? row22839Orientation.signs box22839_7_gram72_run0 0 0 0 5 (165973325073399) false = box22839_7_gram72_left := by decide +kernel

private def box22839_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram72_run0 0 0 0 5 (165973325073399) true).map Grid.toRows)
private def box22839_7_gram72_right : Option (Grid 12) := box22839_7_gram72_rightRows.map Grid.ofRows
private theorem box22839_7_gram72_right_eq : splitChild? row22839Orientation.signs box22839_7_gram72_run0 0 0 0 5 (165973325073399) true = box22839_7_gram72_right := by decide +kernel

private def box22839_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram72_left.bind (run row22839Orientation.signs 32 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a19873858475437571949874957497549753805391436042753285715371735140519541502164904390215085302130542053203210738584754375719495749754975342537532735180514051954185315021215054205310))).map Grid.toRows)
private def box22839_7_gram73_run0 : Option (Grid 12) := box22839_7_gram73_run0Rows.map Grid.ofRows
private theorem box22839_7_gram73_run0_eq : (box22839_7_gram72_left.bind (run row22839Orientation.signs 32 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a19873858475437571949874957497549753805391436042753285715371735140519541502164904390215085302130542053203210738584754375719495749754975342537532735180514051954185315021215054205310)) = box22839_7_gram73_run0 := by decide +kernel

private def box22839_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram73_run0.bind (run row22839Orientation.signs 32 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a198738584754375719498749574975497538053914360427532))).map Grid.toRows)
private def box22839_7_gram73_run32 : Option (Grid 12) := box22839_7_gram73_run32Rows.map Grid.ofRows
private theorem box22839_7_gram73_run32_eq : (box22839_7_gram73_run0.bind (run row22839Orientation.signs 32 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a198738584754375719498749574975497538053914360427532)) = box22839_7_gram73_run32 := by decide +kernel

private def box22839_7_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram73_run32.bind (run row22839Orientation.signs 32 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a253925342538053914360527532))).map Grid.toRows)
private def box22839_7_gram73_run64 : Option (Grid 12) := box22839_7_gram73_run64Rows.map Grid.ofRows
private theorem box22839_7_gram73_run64_eq : (box22839_7_gram73_run32.bind (run row22839Orientation.signs 32 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a253925342538053914360527532)) = box22839_7_gram73_run64 := by decide +kernel

private def box22839_7_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram73_run64.bind (run row22839Orientation.signs 12 0x60b5b0a46593b4626352b0526042b2a15371425140519541))).map Grid.toRows)
private def box22839_7_gram73_run96 : Option (Grid 12) := box22839_7_gram73_run96Rows.map Grid.ofRows
private theorem box22839_7_gram73_run96_eq : (box22839_7_gram73_run64.bind (run row22839Orientation.signs 12 0x60b5b0a46593b4626352b0526042b2a15371425140519541)) = box22839_7_gram73_run96 := by decide +kernel

private theorem box22839_7_gram73_run : box22839_7_gram72_left.bind (run row22839Orientation.signs 108 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a19873858475437571949874957497549753805391436042753285715371735140519541502164904390215085302130542053203210738584754375719495749754975342537532735180514051954185315021215054205310) = box22839_7_gram73_run96 :=
  run_from_eq row22839Orientation.signs 32 76 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a19873858475437571949874957497549753805391436042753285715371735140519541502164904390215085302130542053203210738584754375719495749754975342537532735180514051954185315021215054205310 box22839_7_gram73_run0_eq (run_from_eq row22839Orientation.signs 32 44 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a198738584754375719498749574975497538053914360427532 box22839_7_gram73_run32_eq (run_from_eq row22839Orientation.signs 32 12 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a253925342538053914360527532 box22839_7_gram73_run64_eq (box22839_7_gram73_run96_eq)))

def box22839_7_gram73 : Tree 12 := .close 108 0x60b5b0a46593b4626352b0526042b2a1537142514051954150216490215065406340a2402130542053203210a198a098b1a5b295a095738543757194a584a974987495749754a1549753a2539253425380539143605275328571537173514051a541954150216490439021506540853084302130542053103210a798a398a19873858475437571949874957497549753805391436042753285715371735140519541502164904390215085302130542053203210738584754375719495749754975342537532735180514051954185315021215054205310
private theorem box22839_7_gram73_checked : box22839_7_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram73_run (by decide +kernel)

private def box22839_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram72_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_7_gram74_run0 : Option (Grid 12) := box22839_7_gram74_run0Rows.map Grid.ofRows
private theorem box22839_7_gram74_run0_eq : (box22839_7_gram72_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_7_gram74_run0 := by decide +kernel

private theorem box22839_7_gram74_run : box22839_7_gram72_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_7_gram74_run0 :=
  box22839_7_gram74_run0_eq

private def box22839_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram74_run0 0 0 4 5 (184092476015230) false).map Grid.toRows)
private def box22839_7_gram74_left : Option (Grid 12) := box22839_7_gram74_leftRows.map Grid.ofRows
private theorem box22839_7_gram74_left_eq : splitChild? row22839Orientation.signs box22839_7_gram74_run0 0 0 4 5 (184092476015230) false = box22839_7_gram74_left := by decide +kernel

private def box22839_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram74_run0 0 0 4 5 (184092476015230) true).map Grid.toRows)
private def box22839_7_gram74_right : Option (Grid 12) := box22839_7_gram74_rightRows.map Grid.ofRows
private theorem box22839_7_gram74_right_eq : splitChild? row22839Orientation.signs box22839_7_gram74_run0 0 0 4 5 (184092476015230) true = box22839_7_gram74_right := by decide +kernel

private def box22839_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram74_left.bind (run row22839Orientation.signs 21 0x4253a54164903240a798a19898749754425360429541649043908475a15442539143604243514051a541))).map Grid.toRows)
private def box22839_7_gram75_run0 : Option (Grid 12) := box22839_7_gram75_run0Rows.map Grid.ofRows
private theorem box22839_7_gram75_run0_eq : (box22839_7_gram74_left.bind (run row22839Orientation.signs 21 0x4253a54164903240a798a19898749754425360429541649043908475a15442539143604243514051a541)) = box22839_7_gram75_run0 := by decide +kernel

private theorem box22839_7_gram75_run : box22839_7_gram74_left.bind (run row22839Orientation.signs 21 0x4253a54164903240a798a19898749754425360429541649043908475a15442539143604243514051a541) = box22839_7_gram75_run0 :=
  box22839_7_gram75_run0_eq

private def box22839_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram75_run0 0 0 0 5 (186358347733687) false).map Grid.toRows)
private def box22839_7_gram75_left : Option (Grid 12) := box22839_7_gram75_leftRows.map Grid.ofRows
private theorem box22839_7_gram75_left_eq : splitChild? row22839Orientation.signs box22839_7_gram75_run0 0 0 0 5 (186358347733687) false = box22839_7_gram75_left := by decide +kernel

private def box22839_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram75_run0 0 0 0 5 (186358347733687) true).map Grid.toRows)
private def box22839_7_gram75_right : Option (Grid 12) := box22839_7_gram75_rightRows.map Grid.ofRows
private theorem box22839_7_gram75_right_eq : splitChild? row22839Orientation.signs box22839_7_gram75_run0 0 0 0 5 (186358347733687) true = box22839_7_gram75_right := by decide +kernel

private def box22839_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram75_left.bind (run row22839Orientation.signs 32 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198a098a97498749754809397534253914360427532a051a5419541649043903240a798a19898758475957497534253954391436042753273514351405185315310))).map Grid.toRows)
private def box22839_7_gram76_run0 : Option (Grid 12) := box22839_7_gram76_run0Rows.map Grid.ofRows
private theorem box22839_7_gram76_run0_eq : (box22839_7_gram75_left.bind (run row22839Orientation.signs 32 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198a098a97498749754809397534253914360427532a051a5419541649043903240a798a19898758475957497534253954391436042753273514351405185315310)) = box22839_7_gram76_run0 := by decide +kernel

private def box22839_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram76_run0.bind (run row22839Orientation.signs 19 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198))).map Grid.toRows)
private def box22839_7_gram76_run32 : Option (Grid 12) := box22839_7_gram76_run32Rows.map Grid.ofRows
private theorem box22839_7_gram76_run32_eq : (box22839_7_gram76_run0.bind (run row22839Orientation.signs 19 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198)) = box22839_7_gram76_run32 := by decide +kernel

private theorem box22839_7_gram76_run : box22839_7_gram75_left.bind (run row22839Orientation.signs 51 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198a098a97498749754809397534253914360427532a051a5419541649043903240a798a19898758475957497534253954391436042753273514351405185315310) = box22839_7_gram76_run32 :=
  run_from_eq row22839Orientation.signs 32 19 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198a098a97498749754809397534253914360427532a051a5419541649043903240a798a19898758475957497534253954391436042753273514351405185315310 box22839_7_gram76_run0_eq (box22839_7_gram76_run32_eq)

def box22839_7_gram76 : Tree 12 := .close 51 0x9065659390536352956065baa5b6a6b5659363426042a54195416490a640654063403240a198a098a97498749754809397534253914360427532a051a5419541649043903240a798a19898758475957497534253954391436042753273514351405185315310
private theorem box22839_7_gram76_checked : box22839_7_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram76_run (by decide +kernel)

private def box22839_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram75_right.bind (run row22839Orientation.signs 32 0xa096a6b5a974a754659397539543634260424351a54153415431649043903240a798a198a09898757594a974975480934093975342539543914390434351a051405195315310))).map Grid.toRows)
private def box22839_7_gram77_run0 : Option (Grid 12) := box22839_7_gram77_run0Rows.map Grid.ofRows
private theorem box22839_7_gram77_run0_eq : (box22839_7_gram75_right.bind (run row22839Orientation.signs 32 0xa096a6b5a974a754659397539543634260424351a54153415431649043903240a798a198a09898757594a974975480934093975342539543914390434351a051405195315310)) = box22839_7_gram77_run0 := by decide +kernel

private def box22839_7_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram77_run0.bind (run row22839Orientation.signs 3 0xa096a6b5a974))).map Grid.toRows)
private def box22839_7_gram77_run32 : Option (Grid 12) := box22839_7_gram77_run32Rows.map Grid.ofRows
private theorem box22839_7_gram77_run32_eq : (box22839_7_gram77_run0.bind (run row22839Orientation.signs 3 0xa096a6b5a974)) = box22839_7_gram77_run32 := by decide +kernel

private theorem box22839_7_gram77_run : box22839_7_gram75_right.bind (run row22839Orientation.signs 35 0xa096a6b5a974a754659397539543634260424351a54153415431649043903240a798a198a09898757594a974975480934093975342539543914390434351a051405195315310) = box22839_7_gram77_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0xa096a6b5a974a754659397539543634260424351a54153415431649043903240a798a198a09898757594a974975480934093975342539543914390434351a051405195315310 box22839_7_gram77_run0_eq (box22839_7_gram77_run32_eq)

def box22839_7_gram77 : Tree 12 := .close 35 0xa096a6b5a974a754659397539543634260424351a54153415431649043903240a798a198a09898757594a974975480934093975342539543914390434351a051405195315310
private theorem box22839_7_gram77_checked : box22839_7_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram77_run (by decide +kernel)

def box22839_7_gram75 : Tree 12 := .split 21 0x4253a54164903240a798a19898749754425360429541649043908475a15442539143604243514051a541 0 5 (186358347733687) box22839_7_gram76 box22839_7_gram77
private theorem box22839_7_gram75_checked : box22839_7_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram75_run box22839_7_gram75_left_eq box22839_7_gram75_right_eq box22839_7_gram76_checked box22839_7_gram77_checked

private def box22839_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram74_right.bind (run row22839Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22839_7_gram78_run0 : Option (Grid 12) := box22839_7_gram78_run0Rows.map Grid.ofRows
private theorem box22839_7_gram78_run0_eq : (box22839_7_gram74_right.bind (run row22839Orientation.signs 1 0x5042)) = box22839_7_gram78_run0 := by decide +kernel

private theorem box22839_7_gram78_run : box22839_7_gram74_right.bind (run row22839Orientation.signs 1 0x5042) = box22839_7_gram78_run0 :=
  box22839_7_gram78_run0_eq

def box22839_7_gram78 : Tree 12 := .close 1 0x5042
private theorem box22839_7_gram78_checked : box22839_7_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram78_run (by decide +kernel)

def box22839_7_gram74 : Tree 12 := .split 1 0x5310 4 5 (184092476015230) box22839_7_gram75 box22839_7_gram78
private theorem box22839_7_gram74_checked : box22839_7_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram74_run box22839_7_gram74_left_eq box22839_7_gram74_right_eq box22839_7_gram75_checked box22839_7_gram78_checked

def box22839_7_gram72 : Tree 12 := .split 4 0x5042425391434375 0 5 (165973325073399) box22839_7_gram73 box22839_7_gram74
theorem box22839_7_gram72_checked : box22839_7_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram72_run box22839_7_gram72_left_eq box22839_7_gram72_right_eq box22839_7_gram73_checked box22839_7_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
