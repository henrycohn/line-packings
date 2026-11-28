module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1849

private def images : List Nat := [
  0x9a624056e2339abbd5c02266a644e3a5de404662331698bef451e60231238be9651e60231239204025df4544ed20048a31478da6ebb5020468e22a67a2880146f2435e7bc90203e8c22a2712257680cbac1c45100245a346bcf301196988cbaba0801195b98517a91201194b98517a91245a717a84da180401193a88cbbba08acdc4026e2341abbbe48136a034165a3e481594601191b3e8814546011931224db80cbac1c4011d5b88cb6c2489c584026a233aebbbd44056461220dbc54403e861224d9204023eec55227bbd440468233269452ef889479b080011d6a88cb6c248459f198947ab080bcd4404686121afa204025e2c54cef12217a80cb9b9845100245a2da3cf35100243234b3cf3011d3ba84d81914a3080146e8549e7011d6aa84d8191201194b285371910b4d4404686121afb56081366033965a3d4405e461220db454403e861224da594403e461220da494403ec233229a454405e46121af63af5980878a902b20402522c54cefa594404646121af2004891997a2a2e9514405e06121af4080454a877d9b0a204025df3544edb2040251f3544ed20048a1991b2a6ea2040249f6544edb51420466e23127011d3b284d8191401191b285571912a288013ef0449a7a8910b00cb9b9849808cb08cbaba08]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x29d340a74b032ae011349029d300cab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (50, 0x38fbadcb54038fb8879d276edebdad3346b9f9dad33e0f16298d2aa678c998d2b85f14e50bade5afba16bee936ee4958d8a525c5939de94e77a9297c84416f10a2f73c45e4e34d01e74a4da434325658b9f770f1a083c67c135340a39b60f1af03c6a91353a081ddc246e2481ddd1e74a061be0134cb85649c134cec3c5890a64802993b0a648829917)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (96, 0xc5b3672a746cb2ad743db078fb1b3b66dca9d29cb573a30f928dc06c5b3baeaa7bbb300a8c3e1a3700f16cdabaa9e2ecbffa30f9a8dc08c5b372eaa7dbb30128c3e0a3700b06bbcbaa9deecbfea30f968dc07678d82eaa7cbb300e8c3e3a37016f6258baa9eaecc01a4f7528db4ab576f6c8ec8ba9fddfbeb1a4f7428db47b57716c8f12ba9fd9fbebda4f7468db4cb57722c8f10ac97caa3613a4f7168db469d3c1a308619a474259885a4f71a8db4b9d3c2a308709a4daa59b809d3cb630ac9a4f72a8db499d3b8a3079e9a472a5987c90618a30ab5745b0e1d9948b7225d1453744d5dfb43c745af61d993838969d143f744d41fb442745af9e344878d165d1440744d45cb48a),
      (7, 0x343db2876beb16cedca9d272cab7d0f6be1daf8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 6 31 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (49, 0x343d5c876affb581fca9faf2cb11ca9de72cacfd0f56a1dabce961132a776cb2b309188924622b9184cca9fcb89d3c246e1c91b88a30e8e8dbcec5b3b2eaa8abb303e8c3a1a36f3316cd8baaa22ecc0da30e928dbcfc5b36eeaa8bbb304373f65dcfda76bf61d462eb518c00a6314298c60a62a35192fd464d76b511dad44b6b508d4619f5186e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 7, 5, 2, 0, 2, 0, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 2, 0, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 4, 1] 9 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (5, 0x3e4b50f744a3dd17d0f163bc075a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 1, 0, 0, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 1, 0, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 2, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1849
