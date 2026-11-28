module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

/-! # Motion replay on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram43_right.bind (run (encodedSigns sides) 32 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b590925043baa6b852a842b7b186a2b5b8a59485b394a2648672b4628742a5426381b871643152a842b743a6b186a2b576b28672b0526381b451763184316431b590b250))).map Grid.toRows)
private def box255_gram45_run0 : Option (Grid 12) := box255_gram45_run0Rows.map Grid.ofRows
private theorem box255_gram45_run0_eq : (box255_gram43_right.bind (run (encodedSigns sides) 32 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b590925043baa6b852a842b7b186a2b5b8a59485b394a2648672b4628742a5426381b871643152a842b743a6b186a2b576b28672b0526381b451763184316431b590b250)) = box255_gram45_run0 := by decide +kernel

private def box255_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram45_run0.bind (run (encodedSigns sides) 32 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b5909250))).map Grid.toRows)
private def box255_gram45_run32 : Option (Grid 12) := box255_gram45_run32Rows.map Grid.ofRows
private theorem box255_gram45_run32_eq : (box255_gram45_run0.bind (run (encodedSigns sides) 32 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b5909250)) = box255_gram45_run32 := by decide +kernel

private def box255_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram45_run32.bind (run (encodedSigns sides) 6 0x613063b9b3a4b394b462b452))).map Grid.toRows)
private def box255_gram45_run64 : Option (Grid 12) := box255_gram45_run64Rows.map Grid.ofRows
private theorem box255_gram45_run64_eq : (box255_gram45_run32.bind (run (encodedSigns sides) 6 0x613063b9b3a4b394b462b452)) = box255_gram45_run64 := by decide +kernel

private theorem box255_gram45_run : box255_gram43_right.bind (run (encodedSigns sides) 70 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b590925043baa6b852a842b7b186a2b5b8a59485b394a2648672b4628742a5426381b871643152a842b743a6b186a2b576b28672b0526381b451763184316431b590b250) = box255_gram45_run64 :=
  run_from_eq (encodedSigns sides) 32 38 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b590925043baa6b852a842b7b186a2b5b8a59485b394a2648672b4628742a5426381b871643152a842b743a6b186a2b576b28672b0526381b451763184316431b590b250 box255_gram45_run0_eq (run_from_eq (encodedSigns sides) 32 6 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b5909250 box255_gram45_run32_eq (box255_gram45_run64_eq))

def box255_gram45 : Tree 12 := .close 70 0x613063b9b3a4b394b462b452604264314031b5904290631043ba63b960b952a842b7b086a2b5b2a59485b3a4b394a2649264a893a943b4629642a5426042b4515041843164314031b590925043baa6b852a842b7b186a2b5b8a59485b394a2648672b4628742a5426381b871643152a842b743a6b186a2b576b28672b0526381b451763184316431b590b250
theorem box255_gram45_checked : box255_gram45.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram43_right = true :=
  Tree.checkToFrom_close_eq box255_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
