module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1977_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_24_gram1978_run0 : Option (Grid 12) := box27686_24_gram1978_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1978_run0_eq : (box27686_24_gram1977_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_24_gram1978_run0 := by decide +kernel

private theorem box27686_24_gram1978_run : box27686_24_gram1977_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_24_gram1978_run0 :=
  box27686_24_gram1978_run0_eq

private def box27686_24_gram1978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1978_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1978_left : Option (Grid 12) := box27686_24_gram1978_leftRows.map Grid.ofRows
private theorem box27686_24_gram1978_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1978_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1978_left := by decide +kernel

private def box27686_24_gram1978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1978_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1978_right : Option (Grid 12) := box27686_24_gram1978_rightRows.map Grid.ofRows
private theorem box27686_24_gram1978_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1978_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1978_right := by decide +kernel

private def box27686_24_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1978_left.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_24_gram1979_run0 : Option (Grid 12) := box27686_24_gram1979_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1979_run0_eq : (box27686_24_gram1978_left.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_24_gram1979_run0 := by decide +kernel

private theorem box27686_24_gram1979_run : box27686_24_gram1978_left.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_24_gram1979_run0 :=
  box27686_24_gram1979_run0_eq

private def box27686_24_gram1979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1979_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1979_left : Option (Grid 12) := box27686_24_gram1979_leftRows.map Grid.ofRows
private theorem box27686_24_gram1979_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1979_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1979_left := by decide +kernel

private def box27686_24_gram1979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1979_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1979_right : Option (Grid 12) := box27686_24_gram1979_rightRows.map Grid.ofRows
private theorem box27686_24_gram1979_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1979_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1979_right := by decide +kernel

private def box27686_24_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1979_left.bind (run row27686Orientation.signs 30 0x819391739783807387a1874181939173978387a181939173978387a181939840847184a08193984084939840807384a787a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1980_run0 : Option (Grid 12) := box27686_24_gram1980_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1980_run0_eq : (box27686_24_gram1979_left.bind (run row27686Orientation.signs 30 0x819391739783807387a1874181939173978387a181939173978387a181939840847184a08193984084939840807384a787a3a07387a175a1a471a371)) = box27686_24_gram1980_run0 := by decide +kernel

private theorem box27686_24_gram1980_run : box27686_24_gram1979_left.bind (run row27686Orientation.signs 30 0x819391739783807387a1874181939173978387a181939173978387a181939840847184a08193984084939840807384a787a3a07387a175a1a471a371) = box27686_24_gram1980_run0 :=
  box27686_24_gram1980_run0_eq

private def box27686_24_gram1980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1980_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1980_left : Option (Grid 12) := box27686_24_gram1980_leftRows.map Grid.ofRows
private theorem box27686_24_gram1980_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1980_run0 0 0 3 7 (72459287386114) false = box27686_24_gram1980_left := by decide +kernel

private def box27686_24_gram1980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1980_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1980_right : Option (Grid 12) := box27686_24_gram1980_rightRows.map Grid.ofRows
private theorem box27686_24_gram1980_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1980_run0 0 0 3 7 (72459287386114) true = box27686_24_gram1980_right := by decide +kernel

private def box27686_24_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1980_left.bind (run row27686Orientation.signs 32 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a653635287a184718741903142a0917481939783a273527391732173637287a184a187414031327084938193a9839783a07376539143637287a1a3715371437170319840))).map Grid.toRows)
private def box27686_24_gram1981_run0 : Option (Grid 12) := box27686_24_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1981_run0_eq : (box27686_24_gram1980_left.bind (run row27686Orientation.signs 32 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a653635287a184718741903142a0917481939783a273527391732173637287a184a187414031327084938193a9839783a07376539143637287a1a3715371437170319840)) = box27686_24_gram1981_run0 := by decide +kernel

private def box27686_24_gram1981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1981_run0.bind (run row27686Orientation.signs 32 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a6536352))).map Grid.toRows)
private def box27686_24_gram1981_run32 : Option (Grid 12) := box27686_24_gram1981_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1981_run32_eq : (box27686_24_gram1981_run0.bind (run row27686Orientation.signs 32 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a6536352)) = box27686_24_gram1981_run32 := by decide +kernel

private def box27686_24_gram1981_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1981_run32.bind (run row27686Orientation.signs 16 0x64936472637276327691967197316431762163b996b8b3986175917497839873))).map Grid.toRows)
private def box27686_24_gram1981_run64 : Option (Grid 12) := box27686_24_gram1981_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1981_run64_eq : (box27686_24_gram1981_run32.bind (run row27686Orientation.signs 16 0x64936472637276327691967197316431762163b996b8b3986175917497839873)) = box27686_24_gram1981_run64 := by decide +kernel

private theorem box27686_24_gram1981_run : box27686_24_gram1980_left.bind (run row27686Orientation.signs 80 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a653635287a184718741903142a0917481939783a273527391732173637287a184a187414031327084938193a9839783a07376539143637287a1a3715371437170319840) = box27686_24_gram1981_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a653635287a184718741903142a0917481939783a273527391732173637287a184a187414031327084938193a9839783a07376539143637287a1a3715371437170319840 box27686_24_gram1981_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a6536352 box27686_24_gram1981_run32_eq (box27686_24_gram1981_run64_eq))

def box27686_24_gram1981 : Tree 12 := .close 80 0x64936472637276327691967197316431762163b996b8b398617591749783987391737692967287a19731862192a0a94096b861a5917492a3819397838273917387a187419031a6218621a940984061a5917481939783827391738073a653635287a184718741903142a0917481939783a273527391732173637287a184a187414031327084938193a9839783a07376539143637287a1a3715371437170319840
private theorem box27686_24_gram1981_checked : box27686_24_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1980_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1981_run (by decide +kernel)

private def box27686_24_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1980_right.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1847187419031b398917481939783917387a1847187419840917481939783527391732173807387a184a187414031327084938193978391739143847143717031))).map Grid.toRows)
private def box27686_24_gram1982_run0 : Option (Grid 12) := box27686_24_gram1982_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1982_run0_eq : (box27686_24_gram1980_right.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1847187419031b398917481939783917387a1847187419840917481939783527391732173807387a184a187414031327084938193978391739143847143717031)) = box27686_24_gram1982_run0 := by decide +kernel

private def box27686_24_gram1982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1982_run0.bind (run row27686Orientation.signs 23 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1))).map Grid.toRows)
private def box27686_24_gram1982_run32 : Option (Grid 12) := box27686_24_gram1982_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1982_run32_eq : (box27686_24_gram1982_run0.bind (run row27686Orientation.signs 23 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1)) = box27686_24_gram1982_run32 := by decide +kernel

private theorem box27686_24_gram1982_run : box27686_24_gram1980_right.bind (run row27686Orientation.signs 55 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1847187419031b398917481939783917387a1847187419840917481939783527391732173807387a184a187414031327084938193978391739143847143717031) = box27686_24_gram1982_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1847187419031b398917481939783917387a1847187419840917481939783527391732173807387a184a187414031327084938193978391739143847143717031 box27686_24_gram1982_run0_eq (box27686_24_gram1982_run32_eq)

def box27686_24_gram1982 : Tree 12 := .close 55 0x52b6b28182718731b198b597b184819382739173b78195718471973184909840b1849174b7939783b183807387a1847187419031b398917481939783917387a1847187419840917481939783527391732173807387a184a187414031327084938193978391739143847143717031
private theorem box27686_24_gram1982_checked : box27686_24_gram1982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1980_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1982_run (by decide +kernel)

def box27686_24_gram1980 : Tree 12 := .split 30 0x819391739783807387a1874181939173978387a181939173978387a181939840847184a08193984084939840807384a787a3a07387a175a1a471a371 3 7 (72459287386114) box27686_24_gram1981 box27686_24_gram1982
private theorem box27686_24_gram1980_checked : box27686_24_gram1980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1979_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1980_run box27686_24_gram1980_left_eq box27686_24_gram1980_right_eq box27686_24_gram1981_checked box27686_24_gram1982_checked

private def box27686_24_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1979_right.bind (run row27686Orientation.signs 10 0x7653637298408073507384a787a375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1983_run0 : Option (Grid 12) := box27686_24_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1983_run0_eq : (box27686_24_gram1979_right.bind (run row27686Orientation.signs 10 0x7653637298408073507384a787a375a1a471a371)) = box27686_24_gram1983_run0 := by decide +kernel

private theorem box27686_24_gram1983_run : box27686_24_gram1979_right.bind (run row27686Orientation.signs 10 0x7653637298408073507384a787a375a1a471a371) = box27686_24_gram1983_run0 :=
  box27686_24_gram1983_run0_eq

private def box27686_24_gram1983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1983_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1983_left : Option (Grid 12) := box27686_24_gram1983_leftRows.map Grid.ofRows
private theorem box27686_24_gram1983_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1983_run0 0 0 3 7 (72459287386114) false = box27686_24_gram1983_left := by decide +kernel

private def box27686_24_gram1983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1983_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1983_right : Option (Grid 12) := box27686_24_gram1983_rightRows.map Grid.ofRows
private theorem box27686_24_gram1983_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1983_run0 0 0 3 7 (72459287386114) true = box27686_24_gram1983_right := by decide +kernel

private def box27686_24_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1983_left.bind (run row27686Orientation.signs 32 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1a621984061a58193a6536352847198409740849381939783a2735273217380739843914390436372847140313270984084a743a787a384937653a37153717031))).map Grid.toRows)
private def box27686_24_gram1984_run0 : Option (Grid 12) := box27686_24_gram1984_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1984_run0_eq : (box27686_24_gram1983_left.bind (run row27686Orientation.signs 32 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1a621984061a58193a6536352847198409740849381939783a2735273217380739843914390436372847140313270984084a743a787a384937653a37153717031)) = box27686_24_gram1984_run0 := by decide +kernel

private def box27686_24_gram1984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1984_run0.bind (run row27686Orientation.signs 21 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1))).map Grid.toRows)
private def box27686_24_gram1984_run32 : Option (Grid 12) := box27686_24_gram1984_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1984_run32_eq : (box27686_24_gram1984_run0.bind (run row27686Orientation.signs 21 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1)) = box27686_24_gram1984_run32 := by decide +kernel

private theorem box27686_24_gram1984_run : box27686_24_gram1983_left.bind (run row27686Orientation.signs 53 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1a621984061a58193a6536352847198409740849381939783a2735273217380739843914390436372847140313270984084a743a787a384937653a37153717031) = box27686_24_gram1984_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1a621984061a58193a6536352847198409740849381939783a2735273217380739843914390436372847140313270984084a743a787a384937653a37153717031 box27686_24_gram1984_run0_eq (box27686_24_gram1984_run32_eq)

def box27686_24_gram1984 : Tree 12 := .close 53 0x409898b68073967184718621762196b861a59783827376a287a1a6218621984061a581938273807387a1a621984061a58193a6536352847198409740849381939783a2735273217380739843914390436372847140313270984084a743a787a384937653a37153717031
private theorem box27686_24_gram1984_checked : box27686_24_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1983_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1984_run (by decide +kernel)

private def box27686_24_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1983_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a1874181939873a273527363729571847132a0984097408493819321737653914390436372a051503140313270984084a743a787a3807376536372a3715371973170313270))).map Grid.toRows)
private def box27686_24_gram1985_run0 : Option (Grid 12) := box27686_24_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1985_run0_eq : (box27686_24_gram1983_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a1874181939873a273527363729571847132a0984097408493819321737653914390436372a051503140313270984084a743a787a3807376536372a3715371973170313270)) = box27686_24_gram1985_run0 := by decide +kernel

private def box27686_24_gram1985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1985_run0.bind (run row27686Orientation.signs 27 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a187418193))).map Grid.toRows)
private def box27686_24_gram1985_run32 : Option (Grid 12) := box27686_24_gram1985_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1985_run32_eq : (box27686_24_gram1985_run0.bind (run row27686Orientation.signs 27 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a187418193)) = box27686_24_gram1985_run32 := by decide +kernel

private theorem box27686_24_gram1985_run : box27686_24_gram1983_right.bind (run row27686Orientation.signs 59 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a1874181939873a273527363729571847132a0984097408493819321737653914390436372a051503140313270984084a743a787a3807376536372a3715371973170313270) = box27686_24_gram1985_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a1874181939873a273527363729571847132a0984097408493819321737653914390436372a051503140313270984084a743a787a3807376536372a3715371973170313270 box27686_24_gram1985_run0_eq (box27686_24_gram1985_run32_eq)

def box27686_24_gram1985 : Tree 12 := .close 59 0x61b8b19898b696756175b18396718621762196b8b39861a5a6218621984061a58471a62161a582738073a6537653635287a1874181939873a273527363729571847132a0984097408493819321737653914390436372a051503140313270984084a743a787a3807376536372a3715371973170313270
private theorem box27686_24_gram1985_checked : box27686_24_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1983_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1985_run (by decide +kernel)

def box27686_24_gram1983 : Tree 12 := .split 10 0x7653637298408073507384a787a375a1a471a371 3 7 (72459287386114) box27686_24_gram1984 box27686_24_gram1985
private theorem box27686_24_gram1983_checked : box27686_24_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1979_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1983_run box27686_24_gram1983_left_eq box27686_24_gram1983_right_eq box27686_24_gram1984_checked box27686_24_gram1985_checked

def box27686_24_gram1979 : Tree 12 := .split 4 0x4031914343717031 1 10 (128860601135484) box27686_24_gram1980 box27686_24_gram1983
private theorem box27686_24_gram1979_checked : box27686_24_gram1979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1978_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1979_run box27686_24_gram1979_left_eq box27686_24_gram1979_right_eq box27686_24_gram1980_checked box27686_24_gram1983_checked

private def box27686_24_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1978_right.bind (run row27686Orientation.signs 6 0x32705073a07275a143717031))).map Grid.toRows)
private def box27686_24_gram1986_run0 : Option (Grid 12) := box27686_24_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1986_run0_eq : (box27686_24_gram1978_right.bind (run row27686Orientation.signs 6 0x32705073a07275a143717031)) = box27686_24_gram1986_run0 := by decide +kernel

private theorem box27686_24_gram1986_run : box27686_24_gram1978_right.bind (run row27686Orientation.signs 6 0x32705073a07275a143717031) = box27686_24_gram1986_run0 :=
  box27686_24_gram1986_run0_eq

private def box27686_24_gram1986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1986_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1986_left : Option (Grid 12) := box27686_24_gram1986_leftRows.map Grid.ofRows
private theorem box27686_24_gram1986_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1986_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1986_left := by decide +kernel

private def box27686_24_gram1986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1986_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1986_right : Option (Grid 12) := box27686_24_gram1986_rightRows.map Grid.ofRows
private theorem box27686_24_gram1986_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1986_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1986_right := by decide +kernel

private def box27686_24_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1986_left.bind (run row27686Orientation.signs 32 0x9840847187a184a0819380737653637287a19840819384a0984084938073a0517051503184a09840a073807391435371403184a743a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1987_run0 : Option (Grid 12) := box27686_24_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1987_run0_eq : (box27686_24_gram1986_left.bind (run row27686Orientation.signs 32 0x9840847187a184a0819380737653637287a19840819384a0984084938073a0517051503184a09840a073807391435371403184a743a787a387a175a1a471a371)) = box27686_24_gram1987_run0 := by decide +kernel

private theorem box27686_24_gram1987_run : box27686_24_gram1986_left.bind (run row27686Orientation.signs 32 0x9840847187a184a0819380737653637287a19840819384a0984084938073a0517051503184a09840a073807391435371403184a743a787a387a175a1a471a371) = box27686_24_gram1987_run0 :=
  box27686_24_gram1987_run0_eq

private def box27686_24_gram1987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1987_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1987_left : Option (Grid 12) := box27686_24_gram1987_leftRows.map Grid.ofRows
private theorem box27686_24_gram1987_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1987_run0 0 0 3 7 (72459287386114) false = box27686_24_gram1987_left := by decide +kernel

private def box27686_24_gram1987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1987_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1987_right : Option (Grid 12) := box27686_24_gram1987_rightRows.map Grid.ofRows
private theorem box27686_24_gram1987_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1987_run0 0 0 3 7 (72459287386114) true = box27686_24_gram1987_right := by decide +kernel

private def box27686_24_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1987_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984096b861a59783827387a184719731a6218621984061a584938193a273827321738073a653765391439043635287a14031327043a78193527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1988_run0 : Option (Grid 12) := box27686_24_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1988_run0_eq : (box27686_24_gram1987_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984096b861a59783827387a184719731a6218621984061a584938193a273827321738073a653765391439043635287a14031327043a78193527391436372a3715371437170313270)) = box27686_24_gram1988_run0 := by decide +kernel

private def box27686_24_gram1988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1988_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b66175967186217621984096b861a59783))).map Grid.toRows)
private def box27686_24_gram1988_run32 : Option (Grid 12) := box27686_24_gram1988_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1988_run32_eq : (box27686_24_gram1988_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b66175967186217621984096b861a59783)) = box27686_24_gram1988_run32 := by decide +kernel

private theorem box27686_24_gram1988_run : box27686_24_gram1987_left.bind (run row27686Orientation.signs 44 0x826186b996b898b66175967186217621984096b861a59783827387a184719731a6218621984061a584938193a273827321738073a653765391439043635287a14031327043a78193527391436372a3715371437170313270) = box27686_24_gram1988_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b66175967186217621984096b861a59783827387a184719731a6218621984061a584938193a273827321738073a653765391439043635287a14031327043a78193527391436372a3715371437170313270 box27686_24_gram1988_run0_eq (box27686_24_gram1988_run32_eq)

def box27686_24_gram1988 : Tree 12 := .close 44 0x826186b996b898b66175967186217621984096b861a59783827387a184719731a6218621984061a584938193a273827321738073a653765391439043635287a14031327043a78193527391436372a3715371437170313270
private theorem box27686_24_gram1988_checked : box27686_24_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1987_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1988_run (by decide +kernel)

private def box27686_24_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1987_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967596718621762196b861a5a6218621984061a595718471a62161a5978382738073a6537653635287a197318193a27352732173914390436372327043a7a37153717031))).map Grid.toRows)
private def box27686_24_gram1989_run0 : Option (Grid 12) := box27686_24_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1989_run0_eq : (box27686_24_gram1987_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967596718621762196b861a5a6218621984061a595718471a62161a5978382738073a6537653635287a197318193a27352732173914390436372327043a7a37153717031)) = box27686_24_gram1989_run0 := by decide +kernel

private def box27686_24_gram1989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1989_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759671))).map Grid.toRows)
private def box27686_24_gram1989_run32 : Option (Grid 12) := box27686_24_gram1989_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1989_run32_eq : (box27686_24_gram1989_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759671)) = box27686_24_gram1989_run32 := by decide +kernel

private theorem box27686_24_gram1989_run : box27686_24_gram1987_right.bind (run row27686Orientation.signs 37 0x86b996b898b6967596718621762196b861a5a6218621984061a595718471a62161a5978382738073a6537653635287a197318193a27352732173914390436372327043a7a37153717031) = box27686_24_gram1989_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b6967596718621762196b861a5a6218621984061a595718471a62161a5978382738073a6537653635287a197318193a27352732173914390436372327043a7a37153717031 box27686_24_gram1989_run0_eq (box27686_24_gram1989_run32_eq)

def box27686_24_gram1989 : Tree 12 := .close 37 0x86b996b898b6967596718621762196b861a5a6218621984061a595718471a62161a5978382738073a6537653635287a197318193a27352732173914390436372327043a7a37153717031
private theorem box27686_24_gram1989_checked : box27686_24_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1987_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1989_run (by decide +kernel)

def box27686_24_gram1987 : Tree 12 := .split 32 0x9840847187a184a0819380737653637287a19840819384a0984084938073a0517051503184a09840a073807391435371403184a743a787a387a175a1a471a371 3 7 (72459287386114) box27686_24_gram1988 box27686_24_gram1989
private theorem box27686_24_gram1987_checked : box27686_24_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1986_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1987_run box27686_24_gram1987_left_eq box27686_24_gram1987_right_eq box27686_24_gram1988_checked box27686_24_gram1989_checked

private def box27686_24_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1986_right.bind (run row27686Orientation.signs 5 0x76a2a27375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1990_run0 : Option (Grid 12) := box27686_24_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1990_run0_eq : (box27686_24_gram1986_right.bind (run row27686Orientation.signs 5 0x76a2a27375a1a471a371)) = box27686_24_gram1990_run0 := by decide +kernel

private theorem box27686_24_gram1990_run : box27686_24_gram1986_right.bind (run row27686Orientation.signs 5 0x76a2a27375a1a471a371) = box27686_24_gram1990_run0 :=
  box27686_24_gram1990_run0_eq

private def box27686_24_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1990_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1990_left : Option (Grid 12) := box27686_24_gram1990_leftRows.map Grid.ofRows
private theorem box27686_24_gram1990_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1990_run0 0 0 3 7 (72459287386114) false = box27686_24_gram1990_left := by decide +kernel

private def box27686_24_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1990_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1990_right : Option (Grid 12) := box27686_24_gram1990_rightRows.map Grid.ofRows
private theorem box27686_24_gram1990_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1990_run0 0 0 3 7 (72459287386114) true = box27686_24_gram1990_right := by decide +kernel

private def box27686_24_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1990_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996756175819382a1967195719731762198a084a0a94061a5827321738073a6537653914390436352a05150314031327084a743a787a352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1991_run0 : Option (Grid 12) := box27686_24_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1991_run0_eq : (box27686_24_gram1990_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996756175819382a1967195719731762198a084a0a94061a5827321738073a6537653914390436352a05150314031327084a743a787a352736372a072a3715371437170313270)) = box27686_24_gram1991_run0 := by decide +kernel

private def box27686_24_gram1991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1991_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984086b9967561758193))).map Grid.toRows)
private def box27686_24_gram1991_run32 : Option (Grid 12) := box27686_24_gram1991_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1991_run32_eq : (box27686_24_gram1991_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984086b9967561758193)) = box27686_24_gram1991_run32 := by decide +kernel

private theorem box27686_24_gram1991_run : box27686_24_gram1990_left.bind (run row27686Orientation.signs 43 0x86b996b898b6967186217621984086b996756175819382a1967195719731762198a084a0a94061a5827321738073a6537653914390436352a05150314031327084a743a787a352736372a072a3715371437170313270) = box27686_24_gram1991_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186217621984086b996756175819382a1967195719731762198a084a0a94061a5827321738073a6537653914390436352a05150314031327084a743a787a352736372a072a3715371437170313270 box27686_24_gram1991_run0_eq (box27686_24_gram1991_run32_eq)

def box27686_24_gram1991 : Tree 12 := .close 43 0x86b996b898b6967186217621984086b996756175819382a1967195719731762198a084a0a94061a5827321738073a6537653914390436352a05150314031327084a743a787a352736372a072a3715371437170313270
private theorem box27686_24_gram1991_checked : box27686_24_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1990_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1991_run (by decide +kernel)

private def box27686_24_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1990_right.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621984061a58493819395719731a62198a084a0a94061a58493a273827321738073a6537653914363524031327043a787a35273a0736372a072a371537170313270))).map Grid.toRows)
private def box27686_24_gram1992_run0 : Option (Grid 12) := box27686_24_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1992_run0_eq : (box27686_24_gram1990_right.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621984061a58493819395719731a62198a084a0a94061a58493a273827321738073a6537653914363524031327043a787a35273a0736372a072a371537170313270)) = box27686_24_gram1992_run0 := by decide +kernel

private def box27686_24_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1992_run0.bind (run row27686Orientation.signs 16 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621))).map Grid.toRows)
private def box27686_24_gram1992_run32 : Option (Grid 12) := box27686_24_gram1992_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1992_run32_eq : (box27686_24_gram1992_run0.bind (run row27686Orientation.signs 16 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621)) = box27686_24_gram1992_run32 := by decide +kernel

private theorem box27686_24_gram1992_run : box27686_24_gram1990_right.bind (run row27686Orientation.signs 48 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621984061a58493819395719731a62198a084a0a94061a58493a273827321738073a6537653914363524031327043a787a35273a0736372a072a371537170313270) = box27686_24_gram1992_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621984061a58493819395719731a62198a084a0a94061a58493a273827321738073a6537653914363524031327043a787a35273a0736372a072a371537170313270 box27686_24_gram1992_run0_eq (box27686_24_gram1992_run32_eq)

def box27686_24_gram1992 : Tree 12 := .close 48 0x96b898b6967186217621984086b996b882a79675617587a19671847186217621984061a58493819395719731a62198a084a0a94061a58493a273827321738073a6537653914363524031327043a787a35273a0736372a072a371537170313270
private theorem box27686_24_gram1992_checked : box27686_24_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1990_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1992_run (by decide +kernel)

def box27686_24_gram1990 : Tree 12 := .split 5 0x76a2a27375a1a471a371 3 7 (72459287386114) box27686_24_gram1991 box27686_24_gram1992
private theorem box27686_24_gram1990_checked : box27686_24_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1986_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1990_run box27686_24_gram1990_left_eq box27686_24_gram1990_right_eq box27686_24_gram1991_checked box27686_24_gram1992_checked

def box27686_24_gram1986 : Tree 12 := .split 6 0x32705073a07275a143717031 1 10 (128860601135484) box27686_24_gram1987 box27686_24_gram1990
private theorem box27686_24_gram1986_checked : box27686_24_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1978_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1986_run box27686_24_gram1986_left_eq box27686_24_gram1986_right_eq box27686_24_gram1987_checked box27686_24_gram1990_checked

def box27686_24_gram1978 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-60678974701468) box27686_24_gram1979 box27686_24_gram1986
theorem box27686_24_gram1978_checked : box27686_24_gram1978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1977_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1978_run box27686_24_gram1978_left_eq box27686_24_gram1978_right_eq box27686_24_gram1979_checked box27686_24_gram1986_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
