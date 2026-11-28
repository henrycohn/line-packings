module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2449

private def images : List Nat := [
  0xb49e022a834c5860115682055930ce12214510179b8ccac9834c6e0229e7100d572092bc14d6009571852bc10bbc9e022a834c586adde022a434c5867d22022ac34cd86751834cee022a27331c8100938d9540524c22ac71a62e04a861220d2aeeeb0914718138288c055e454ac33b608332c8100938bd54619ca20055bc11280916718159288c98916718158288c5d5c34cee023227951e022ac34c5865d1c34cee02322795de022a834c586b0914718138a88ca49834c6e0229e7100d582092bbd4d9d1834c6e0229e7049834c6a0229e7332220114fada48332881008fbc95012204019cb9de8c13a64019898de8a15224019897de4a05222332c55cdc8352220114f6de4833262011517de88342a40090d7de4a919d4408178b08a122460114f8de8c12a86011914cece1220c300977c954332c8100917d152142a4019cb4cecc55220232c34cdc661a0a200577c914049e022a834c586]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 6, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 6, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (34, 0x444955012093d17ac19c850672a0e0782341680c85f532186cc861a2c49a0a3c11286800a2906106448994860d2aa42ce930672241afac0672ac82fad1e2c3c19ca11a9fd0585f5105160420910c9c182b1e60671f00809002023c0807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (96, 0xa3bc028eb00a3bad98a1f0a3b2188e2e7650404190f0b32f9d9432765249d949810512daad4376510978b045e2b8d78ae25e2325788c8662501a8f206a3c85a8f63728409ca1018279922961382799611616827999f05ca765255b9e6878701dca461728421aad6c7650fdd943b727e6db9e675e2c0d78b055e2b8578ae45e231d788ca6624f99893f662505989426a3d6588ef4623c71a8f5a66288198a230a3c4828f4062399d787775e1de1787793217416a0fe02017d387a14e1e7d387a04e1e78586ed4e21913885e4e2189388634e21753885c4e21853885b4e21815866c4e1b35386c94e1b2d386cc4e1b212804c4e1d69387595019b538ac74e2ab938ac64e2ab528059),
      (10, 0x8c71e1ca4590ab465d9453727e3178b025e2b81788c66624f19893d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (54, 0xa04711d9440a07a9178b065e2b9598afb662c9998b27662bf1788cb66251198945623bd598b8d662e3998a260a3c4198a256239a278b089e2ba2788d05e1de998798661e667877f9a1d29388734e21c5388724e21c13886f4e1b45386cf4e1b41386ce4e1d793875c4e1d7538acc4e2b2938acb4e1d6d38ac94e2b2258d5a96355658cf49630de58c56922f4648bcf92307e48c1d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x4e2ae138ab64e2add38ab5a4163248c38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (15, 0x278b0a9e2ba6788d29e1e05388754e1b4d3875f4e2b3538ab996356e58d569633da58c57922f4248c1e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (14, 0xac2c46d8b11b62baeb08ddac2baed8738b61e22b0788aa19aea866aaa1bf2c866bac1ce2a870b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 1, 0, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 0, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2449
