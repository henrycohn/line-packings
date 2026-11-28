module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0265

private def images : List Nat := [
  0x7026c22aa71a60e3100243233554483008a7466ca80f27c54d00905038468548d921401388c999758204042a55315b07101454a2c1a5c610208954c55b98b1cead8240471d63ab5f2480903894401a0c9a5d4a4e2c2012a79c691d26b7440461e23a4d2c7808a3d4728a58f011475088033a898b25574d840255138c041299333e888008a652227c906301c4656035c90463a9348170308061221523e4a6080a232883be50ac1c6012691adb2838c0255235b40c11a13255e85520e3009348d6d10206755056c94020954899b243a460094d855247004a44aa43c58e041c6012691ada0119d49913162a90408049bced5ac754ce0d019e581880129d34b2aa6008e98ab03224850804a44ef68900349eaac08c92142012b13bda030912a91f153006509142466c7298024262abcc82028c74d433c50251804722ad84a27a4d2c7804a2ceb16100953ce30104a654d17a24020954999ed4425040804a3ced580ce84aa41a58a138c022a914b26670804542ad44a239d5ec480cb29a40129b0aa48e98eb17b12032cb282040255e76ac50200cc455ea90a060114e9a59548eb38b960334a2418046426b754039a62e580cd280738bd89019658be933a9a0120a2510068313375048200ce54e2ca40c2011527b5144080693d5581182510067513164a748246b7180460806742a44cd8aa2804644537190602848a123363802819d5415b252846012086be544d5933c5c2011603204aa40ad938801299333e8880086121ca9c594abe513a9a0120a0110066222f548001199124dc85018233a64ac10a3404022a4f6a2801308aa19337418a011d3156064008811a0a6be5400944651077ca159c1235b8c0230043091062e6ea0044019ca4c592028046445371900238d0ab0699a8045091261e3471802442a47c94c0004674c8d8214c23a934817030804119d353608a42ae3009348d6d851c6012691ada600912a91f15304033a932262c51002552266c90e0004684c8d7a150938c0255235b40411a13535e8a0808852643bd4c0088a954c98b1c24288034a2fa364082046aacad7b0ca20053a3e295098401a934c5f212880352297b5e78564a680482bcf2ac54d00905138803311592a0291006622b0538cc4080483eb259a040090c7d15355004644537190c32880155f19a44e200cc4468a90282332249b90a702b030a6d2ad3404dc6145a55a414119d32360850282342646bd0a,
  0x41194c93d31a00861290e8367480aae3016c9a4b514dc602d91494728be8c480cb29a440090c7c5555440464c557191235102035517946f9c68c480cb2c8d45080d4c5e514c803310fa2a00888cc992ae42a408d1447a4676826233aa46c10a04c468548d7a14242880352717b5c08d18499c6958a04019ca4cd94809c6012b34adae31002432b154c6f8d64c480cb2bcf48cd4d00905]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10600 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 0, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10601 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10602 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10603 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10604 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10605 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x122efd07ad51084b4c40c7a3404394d118d75019293c425a681e3a370f0dad0702f303247941b22f10c91e40648f1c32478c160f670a05390242a0c061f40122f0008961783d69f41eb5460d340c06a24e82856c4121500030f9e0317120109e68061f380112fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10606 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10607 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x240bb8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10608 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10609 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x222f6e10d7c4482b25c32286f182cc38fc03147acbb03b2d8d14976e09ca16072c9643764b11aaca78c8a1c060b2fa2f00cf16b2c90acba58525dba27283b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10610 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x1fc9510f9141a737a8a39bd4c83d9694b224844d7a933e45109e91c689af538511552288ada9e150ccecf9ac6471ff3a32c29cdea2486cb084159dc20ac981c0a418decb0a6d71bd35a5d69a5f358cd164264717d3138de8c1661060b310600bea2f91fa17003e8b6008a3f00c7250daf95934149474763b2d902b2a1a1646d7caca7e82729022a97d614e2834a265fa4e2f8726bd4a128b364900cd2470668)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10611 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10612 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2c8dae9201859b107fcd787b22c891fac1f381ab0874d359da639fe72860f4d88b306784467681fc291c19959eba94cd5f3c65899c0b59d1192ba92ad5a496397d40b59d0d88b2f8c357bc60a5c32fc17b178552cba294751c1592e1eaf570f58ea615005bc4c3ad628756507aa944b77583e69250fb8160f96cb07c744324e328e0a7d47051cae83ae56b2eb230c2a50c92f60f658707b2bcaade7214c8664ab775854bd63a98c9e54ae304a3829e4324dea8e0a354307aa8649cc4f3e6e271c6b138e3629a33ce2c891b16448bcf0678a98795d4c391c261c6c50a368e942c414a1d0d8ad2be52e1510944b782c8dada50fb85242dfc9157b9470bc4a30c2a0f4c0328a12094334cf219a774f480608669f242afd2a243f4d0cd384853f8e23833211c1981040d30800113),
      (49, 0x7a643f3d22bdb94e240f4c5d45143e17ac20b3c4b9c90a7422943edf771795128ae29e5071a2d60b37897430acf6e922af76ee2f9c15ae9f0b582c84e500aed6f7e76b7bb3adf1d1285880e8871273c1d6b9e0eb90abcd4b788705bc438b956115cab052e309cf2c8921b8425c0b236c0944b75583e6ab797c481ecb0c0f657855b949295c59dbb189eda71bc2c891ea61d7c50a35b4944b76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10613 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10614 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10615 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10616 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x414f01c1eca740f65315abcf4c14f0220e87180f6518839faf2d5e7560a78130216d8809292bf5165032489d0124e280927086491303248970124e00c9225404937e0249bc160f572c891b8242df0062440f7168507b29dbfd34481eca64ff44c25abcf0ad5e7b9fa8b2afb0ba50c91339646d71f203caf71683)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10617 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10618 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10619 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x44bab81eca781e5eb5032e4d88cac243cbfb61e3fd90c91fc86c8c983247ee1923f60c91fa8583d602814dc090b7d018910844babe1630d508607607b29e83d94cc1eca3c03121c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10620 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10621 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 7 79 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x10c129c0d90c786c86343646ee160b75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10622 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10623 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10624 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x9177d47d9b0442602708639808960a885019842979921335d8fb35308501a638979b1a177e050ad2c542e6e2224c50866d58c2b484583dc22a173f111263891712448b8962224bf0f1341)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10625 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10626 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x24e3cd5251b58928dacc946d6a442db90f1340)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10627 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10628 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 2, 0, 0, 0, 0, 0, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10629 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10630 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10631 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10632 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10633 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10634 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10635 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10636 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10637 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10638 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10639 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x25616e7280b74)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0265
