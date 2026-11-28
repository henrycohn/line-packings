module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds

/-! # Gram checks for row 22839 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram30_right.bind (run row22839Orientation.signs 2 0x91434375))).map Grid.toRows)
private def box22839_6_gram66_run0 : Option (Grid 12) := box22839_6_gram66_run0Rows.map Grid.ofRows
private theorem box22839_6_gram66_run0_eq : (box22839_6_gram30_right.bind (run row22839Orientation.signs 2 0x91434375)) = box22839_6_gram66_run0 := by decide +kernel

private theorem box22839_6_gram66_run : box22839_6_gram30_right.bind (run row22839Orientation.signs 2 0x91434375) = box22839_6_gram66_run0 :=
  box22839_6_gram66_run0_eq

private def box22839_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram66_run0 0 0 0 5 (163466032778168) false).map Grid.toRows)
private def box22839_6_gram66_left : Option (Grid 12) := box22839_6_gram66_leftRows.map Grid.ofRows
private theorem box22839_6_gram66_left_eq : splitChild? row22839Orientation.signs box22839_6_gram66_run0 0 0 0 5 (163466032778168) false = box22839_6_gram66_left := by decide +kernel

private def box22839_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram66_run0 0 0 0 5 (163466032778168) true).map Grid.toRows)
private def box22839_6_gram66_right : Option (Grid 12) := box22839_6_gram66_rightRows.map Grid.ofRows
private theorem box22839_6_gram66_right_eq : splitChild? row22839Orientation.signs box22839_6_gram66_run0 0 0 0 5 (163466032778168) true = box22839_6_gram66_right := by decide +kernel

private def box22839_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram66_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754a154975391436042753242514051a541954150216490439021508530213054205320321084754375957460427532735142518051405185315021215054205310))).map Grid.toRows)
private def box22839_6_gram67_run0 : Option (Grid 12) := box22839_6_gram67_run0Rows.map Grid.ofRows
private theorem box22839_6_gram67_run0_eq : (box22839_6_gram66_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754a154975391436042753242514051a541954150216490439021508530213054205320321084754375957460427532735142518051405185315021215054205310)) = box22839_6_gram67_run0 := by decide +kernel

private def box22839_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram67_run0.bind (run row22839Orientation.signs 30 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754))).map Grid.toRows)
private def box22839_6_gram67_run32 : Option (Grid 12) := box22839_6_gram67_run32Rows.map Grid.ofRows
private theorem box22839_6_gram67_run32_eq : (box22839_6_gram67_run0.bind (run row22839Orientation.signs 30 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754)) = box22839_6_gram67_run32 := by decide +kernel

private theorem box22839_6_gram67_run : box22839_6_gram66_left.bind (run row22839Orientation.signs 62 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754a154975391436042753242514051a541954150216490439021508530213054205320321084754375957460427532735142518051405185315021215054205310) = box22839_6_gram67_run32 :=
  run_from_eq row22839Orientation.signs 32 30 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754a154975391436042753242514051a541954150216490439021508530213054205320321084754375957460427532735142518051405185315021215054205310 box22839_6_gram67_run0_eq (box22839_6_gram67_run32_eq)

def box22839_6_gram67 : Tree 12 := .close 62 0xa5b6a6b5a640a540a09898749754a054805385715371a0514051954150216490215065402130542053103210a598a095738584757194987495749754a154975391436042753242514051a541954150216490439021508530213054205320321084754375957460427532735142518051405185315021215054205310
private theorem box22839_6_gram67_checked : box22839_6_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram67_run (by decide +kernel)

private theorem box22839_6_gram68_run : box22839_6_gram66_right.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram66_right :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram66_right

private def box22839_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram66_right 0 0 4 5 (183642296086521) false).map Grid.toRows)
private def box22839_6_gram68_left : Option (Grid 12) := box22839_6_gram68_leftRows.map Grid.ofRows
private theorem box22839_6_gram68_left_eq : splitChild? row22839Orientation.signs box22839_6_gram66_right 0 0 4 5 (183642296086521) false = box22839_6_gram68_left := by decide +kernel

private def box22839_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram66_right 0 0 4 5 (183642296086521) true).map Grid.toRows)
private def box22839_6_gram68_right : Option (Grid 12) := box22839_6_gram68_rightRows.map Grid.ofRows
private theorem box22839_6_gram68_right_eq : splitChild? row22839Orientation.signs box22839_6_gram66_right 0 0 4 5 (183642296086521) true = box22839_6_gram68_right := by decide +kernel

private def box22839_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram68_left.bind (run row22839Orientation.signs 4 0x4390a15442534051))).map Grid.toRows)
private def box22839_6_gram69_run0 : Option (Grid 12) := box22839_6_gram69_run0Rows.map Grid.ofRows
private theorem box22839_6_gram69_run0_eq : (box22839_6_gram68_left.bind (run row22839Orientation.signs 4 0x4390a15442534051)) = box22839_6_gram69_run0 := by decide +kernel

private theorem box22839_6_gram69_run : box22839_6_gram68_left.bind (run row22839Orientation.signs 4 0x4390a15442534051) = box22839_6_gram69_run0 :=
  box22839_6_gram69_run0_eq

private def box22839_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram69_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22839_6_gram69_left : Option (Grid 12) := box22839_6_gram69_leftRows.map Grid.ofRows
private theorem box22839_6_gram69_left_eq : splitChild? row22839Orientation.signs box22839_6_gram69_run0 0 0 0 5 (184919983632605) false = box22839_6_gram69_left := by decide +kernel

private def box22839_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram69_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22839_6_gram69_right : Option (Grid 12) := box22839_6_gram69_rightRows.map Grid.ofRows
private theorem box22839_6_gram69_right_eq : splitChild? row22839Orientation.signs box22839_6_gram69_run0 0 0 0 5 (184919983632605) true = box22839_6_gram69_right := by decide +kernel

private def box22839_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram69_left.bind (run row22839Orientation.signs 32 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a974987497548093a083975360427532954164903240a79898749754a354425391436042a541954164904390324084754253914360427532735143518051405185315310))).map Grid.toRows)
private def box22839_6_gram70_run0 : Option (Grid 12) := box22839_6_gram70_run0Rows.map Grid.ofRows
private theorem box22839_6_gram70_run0_eq : (box22839_6_gram69_left.bind (run row22839Orientation.signs 32 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a974987497548093a083975360427532954164903240a79898749754a354425391436042a541954164904390324084754253914360427532735143518051405185315310)) = box22839_6_gram70_run0 := by decide +kernel

private def box22839_6_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram70_run0.bind (run row22839Orientation.signs 32 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a9749874))).map Grid.toRows)
private def box22839_6_gram70_run32 : Option (Grid 12) := box22839_6_gram70_run32Rows.map Grid.ofRows
private theorem box22839_6_gram70_run32_eq : (box22839_6_gram70_run0.bind (run row22839Orientation.signs 32 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a9749874)) = box22839_6_gram70_run32 := by decide +kernel

private def box22839_6_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram70_run32.bind (run row22839Orientation.signs 4 0x50b6b0a6a096a6b5))).map Grid.toRows)
private def box22839_6_gram70_run64 : Option (Grid 12) := box22839_6_gram70_run64Rows.map Grid.ofRows
private theorem box22839_6_gram70_run64_eq : (box22839_6_gram70_run32.bind (run row22839Orientation.signs 4 0x50b6b0a6a096a6b5)) = box22839_6_gram70_run64 := by decide +kernel

private theorem box22839_6_gram70_run : box22839_6_gram69_left.bind (run row22839Orientation.signs 68 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a974987497548093a083975360427532954164903240a79898749754a354425391436042a541954164904390324084754253914360427532735143518051405185315310) = box22839_6_gram70_run64 :=
  run_from_eq row22839Orientation.signs 32 36 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a974987497548093a083975360427532954164903240a79898749754a354425391436042a541954164904390324084754253914360427532735143518051405185315310 box22839_6_gram70_run0_eq (run_from_eq row22839Orientation.signs 32 4 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a9749874 box22839_6_gram70_run32_eq (box22839_6_gram70_run64_eq))

def box22839_6_gram70 : Tree 12 := .close 68 0x50b6b0a6a096a6b5b065a9749753b0526052b261a5416541649095606150a64065baa198a098a5b6a6b5987465936193215380536042a5416490a6406340a198a0988475a974987497548093a083975360427532954164903240a79898749754a354425391436042a541954164904390324084754253914360427532735143518051405185315310
private theorem box22839_6_gram70_checked : box22839_6_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram69_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram70_run (by decide +kernel)

private def box22839_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram69_right.bind (run row22839Orientation.signs 32 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253215395439043504363426042753273514351a54195415341a041543140316490439063403240a798a19897544093985342539543914390434351405195305310))).map Grid.toRows)
private def box22839_6_gram71_run0 : Option (Grid 12) := box22839_6_gram71_run0Rows.map Grid.ofRows
private theorem box22839_6_gram71_run0_eq : (box22839_6_gram69_right.bind (run row22839Orientation.signs 32 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253215395439043504363426042753273514351a54195415341a041543140316490439063403240a798a19897544093985342539543914390434351405195305310)) = box22839_6_gram71_run0 := by decide +kernel

private def box22839_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram71_run0.bind (run row22839Orientation.signs 32 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253))).map Grid.toRows)
private def box22839_6_gram71_run32 : Option (Grid 12) := box22839_6_gram71_run32Rows.map Grid.ofRows
private theorem box22839_6_gram71_run32_eq : (box22839_6_gram71_run0.bind (run row22839Orientation.signs 32 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253)) = box22839_6_gram71_run32 := by decide +kernel

private def box22839_6_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram71_run32.bind (run row22839Orientation.signs 9 0xb0a4b0545093409395439043b462b052b4a1))).map Grid.toRows)
private def box22839_6_gram71_run64 : Option (Grid 12) := box22839_6_gram71_run64Rows.map Grid.ofRows
private theorem box22839_6_gram71_run64_eq : (box22839_6_gram71_run32.bind (run row22839Orientation.signs 9 0xb0a4b0545093409395439043b462b052b4a1)) = box22839_6_gram71_run64 := by decide +kernel

private theorem box22839_6_gram71_run : box22839_6_gram69_right.bind (run row22839Orientation.signs 73 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253215395439043504363426042753273514351a54195415341a041543140316490439063403240a798a19897544093985342539543914390434351405195305310) = box22839_6_gram71_run64 :=
  run_from_eq row22839Orientation.signs 32 41 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253215395439043504363426042753273514351a54195415341a041543140316490439063403240a798a19897544093985342539543914390434351405195305310 box22839_6_gram71_run0_eq (run_from_eq row22839Orientation.signs 32 9 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253 box22839_6_gram71_run32_eq (box22839_6_gram71_run64_eq))

def box22839_6_gram71 : Tree 12 := .close 73 0xb0a4b0545093409395439043b462b052b4a1b2a1a26143515341543164a06490439061902150a640a24053104310a198a098a6b5b1a59875b265a9749754a154a054859365936193809398539753a2534253215395439043504363426042753273514351a54195415341a041543140316490439063403240a798a19897544093985342539543914390434351405195305310
private theorem box22839_6_gram71_checked : box22839_6_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram71_run (by decide +kernel)

def box22839_6_gram69 : Tree 12 := .split 4 0x4390a15442534051 0 5 (184919983632605) box22839_6_gram70 box22839_6_gram71
private theorem box22839_6_gram69_checked : box22839_6_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram69_run box22839_6_gram69_left_eq box22839_6_gram69_right_eq box22839_6_gram70_checked box22839_6_gram71_checked

private def box22839_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram68_right.bind (run row22839Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22839_6_gram72_run0 : Option (Grid 12) := box22839_6_gram72_run0Rows.map Grid.ofRows
private theorem box22839_6_gram72_run0_eq : (box22839_6_gram68_right.bind (run row22839Orientation.signs 1 0x5042)) = box22839_6_gram72_run0 := by decide +kernel

private theorem box22839_6_gram72_run : box22839_6_gram68_right.bind (run row22839Orientation.signs 1 0x5042) = box22839_6_gram72_run0 :=
  box22839_6_gram72_run0_eq

def box22839_6_gram72 : Tree 12 := .close 1 0x5042
private theorem box22839_6_gram72_checked : box22839_6_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram72_run (by decide +kernel)

def box22839_6_gram68 : Tree 12 := .split 0 0x0 4 5 (183642296086521) box22839_6_gram69 box22839_6_gram72
private theorem box22839_6_gram68_checked : box22839_6_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram68_run box22839_6_gram68_left_eq box22839_6_gram68_right_eq box22839_6_gram69_checked box22839_6_gram72_checked

def box22839_6_gram66 : Tree 12 := .split 2 0x91434375 0 5 (163466032778168) box22839_6_gram67 box22839_6_gram68
theorem box22839_6_gram66_checked : box22839_6_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram66_run box22839_6_gram66_left_eq box22839_6_gram66_right_eq box22839_6_gram67_checked box22839_6_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
