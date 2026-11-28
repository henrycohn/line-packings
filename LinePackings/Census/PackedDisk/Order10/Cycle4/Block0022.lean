module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0022

private def images : List Nat := [
  0x3026e231235c1af3aa514900200206121a55b8409a88c89de810248229e76c0066080453e0812a202313371848680d05cdc479d328b0801296374d30200cd14160339336104c9808e4ae068014e232671a452680d05a5c45020c239233ccc87804a8cd849b04e200d05a40a8919338d2e201ca64d233c4ce608044c64a12904019b38b92372e70200cd901c4645233a986988044c5ea01982011317a848710065ce2c20192545233bdd34808c3c54299d2f8b080128074be2c2004a94520230ef50a334808c3bd4220153732271a4d0728402266d201d2531233c448810066ae6e74ccb2004c8a404918487b57063a62011278a9d06080449e6a1290e200cd9c5c6988045a62c038cb2004c8a4487808a8cd8612a2023269718ce6080454a083398201151921d03308012a6903a62341656a048780d26ae049b8cc2004a8a4028115279d2c331c400910928487100664e2a12904019d38b2274be4c2004a009ca232693c5c08119348cea0488e309106ae236266e200cb13906011528b192138803416914146011934b98698804545e801982011517a0025388c89d3333a040090d92880541cc99c692014e64a271a5d33308012a2912986011c99c048518046466e012461220d5b98e9880451e28941a0121e7512487804a89d84011503090f6cc047204682db222988100d09bc007288c48cf171a62011898a80c13880341692014e3090d9c402438c02322b9b920230f150a70680ce58d24201503090f6cc04789126ae06012623396d820003a9af49002201e2449ab818006080451de820146121ed9c1028180453e4c201461220d9b902518046466e01148119919b8024180453e2c12904019ed9c24f51e2c100891410d3008e9ac4853cc02426d341c81008a934488100672e6c01188119d35c04a410068366e748cc2004a8a450438c02326b50a46011914b80e240c2449ab00946011914b880530c243a7171a040090d928806204674d709b5e35c0c022440540c893cad000cc23a0b1a402349446452f121503008e9b40e3308012a292014e309106ce60238c2441ab70090309126ae40238c2441ab000903090f6ac00238c2441ab20186121f38ac806184874e2b,
  0x7a8ec9452400986888044be4a10112719a55c40224a067256d61a220114f9222f3a9b3490027b4ea9452400804888cc9adc879d5193040225931388034169321c2011938a8486180474d70419e012a33611636a6703008e48d719b8c0231c6608044c64a838cb2004c9a440438d0695731020c339654cc043464c72c6920190339235ca4c8880449dea50a2023269718d060804549e871982011519220e3308012a69009c83426b2b440919106956e93222011477a206728402266d010d363a0b1a404331d092c69331e20115282053580ce4c58471904009519b14f3b251490026090401a0b9b8d2680487c544332220112f9284a918046262e02a46121e56c006608044be0a121c4019719304e990065a62c00913611477c406728402262d01146121ed9c0488180453e4c332220114f921868100243e4a121c401991928024308a79e3301188119cb9c004518488366e1220c200cb9bc02349446262f0114e3090d9c40c8880451de803cea6c52400806710024360a034ea83d2400a42680d05a5c470262341656a20d3aa4f49002]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g880 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 0, 0, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x407600000f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g881 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g882 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g883 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g884 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g885 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g886 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g887 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g888 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 1, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g889 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g890 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g891 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g892 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g893 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g894 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g895 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g896 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g897 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g898 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x506e60a0e441815b0302aa06047e0a0e481010a81b11b03623806c47409887813116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g899 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g900 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g901 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g902 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g903 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g904 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g905 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g906 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g907 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g908 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x1001961f1d383a52e07cea80e95be04c4f4098a086ec520c47fe16d0cc2978404e3fe08e8620e29841c15e838b06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g909 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x1140582305ee4508a88a102108231209cea414658643d28fc07e1ee1ce3251a87e05f8f710a190f46321e905e27b0bc1ea1d4bb838b8606e2f409d9da1acbc22416844798388f21e1928d03251a4602980bc29a16479c2ba6dc522a589dc5b09c7ca24172c479a408f247)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g910 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x4f0ad8a066793caff26e17a4dc2dc941c91230ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g911 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x168138291f8e526e30a47e4149b8d291fa8526e880d8a101b1432ce27856b3f429782951f7329169a522d38a4185148b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g912 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0xa424914873da90e7a511e689f50f5436af27d43e4e5c089ba70d32cfc25c97c4b92fa94035d2812da49a0b3ad38a919bf11cf1da30f02148a9a8a13e8eb4e3a2126e38b566870619095ada0d0ab401632138f4c482e41fb1d63f64507b279cfb52f9ecfe03d9fc47b3aa8ca8c71e64cf1821a8776df464a370c9470180a94651724591ea9d69bc148a9473add0e28711b8ad0361dc86c3b88d69959a6ce33328bc657620c778a04e399120b8e11d0bcc199397a9bc09c7aa24172423a1817344e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g913 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1521892a433353bdd0a77bbd4e8fea9d1f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g914 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (79, 0xda52f8e27289c4e476c2f50971b212e364b303c96607dad681f1a92e5b525ba473c8a8c15686e2f2b4841f38b39287012da0bb50d65dd120b3ececaf99d968a5c63b4b8c7a9718119841aae93f6661016ca2830f6332322ad463ce4c359790482ceb173d7306454c2a5617eeb5b029635fbade56b3f978b7219944c5d361e7b1bb8fb5301ec78c3d8f1c7b1d40ca8b51e64d05c259c776df8643d48c87ab5c0bce651680752ef2dee2e1b8bce73ac94e2733ad0b69592fb2b25f6160c5eabaf5e33289a6575c8c777f8d65e5120b3cabd184c1994ab2e2e1acbbc24168157a30173442)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g915 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 4 12 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0xf37761e6eeda90cf67846a0da15d1e11c43be709764b82ea15f9d42c2b7ae646f5886e9b10dcf5ec288ed9724a46e1b591c5255386d5d6f5ca4deb075bb53c376a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g916 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x90597120b382417160926540db6f819f56f377ae02bbbc057767fd42cfd6281e98f63eb1b6548700f8731dec0ff3d3220)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g917 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x389c77325c0db0c1ccc4e219728a6d85ea52e365ca83b41b8bc92cca9d2e31f25c605950fc27b1996503fe3f58147eb026fd62163285542715283e57107cade4e454c40bb25e2dc70e25261796e4932a33d8ddf1930ccf63c79ec7518b948c321eaa2e2768dc5e67eadc3222d4a205e743894a85e5490bca96138b6c1f29883e52f07ca59521b82a436b54868b1d2e154ef7ca9def18e9fd8a748394e90348409f8a0a12a439f23c49e2893ed8f1d14a257a13ea1d3f58054fa876fd61a14479aa7d4397eb0cf1d2e11fac353f58694b92ff1a0244522a63d31ae3d93d11930c8f67f1c38e9b8b94d63251be2e2808a45497eadbb1429dcd8772c4884d88179f0e258a198d1c2f2a384e37907ca560f94a41f293),
      (42, 0x23a5bebcdde979bbc73e218148972c056f180ae84a433de02ba0474b7b80ae83015cfdd42caba8582750b033c13c678277c74b7e9dd47339b86e3a7f4cdab8a74d88f1e2391449bf478cfa9aa968fd6029fac05bf58707eb0e4a23b69fac37bf58718e96f8fd61d1fac39c74fe87eb0dcfd61b6420119c44d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g918 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g919 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb9af09735f72e6beda5c97eb9afbd735f76e6bed5188df35a62e6b4c5aeab71dd56e4baadcf755b8aeab735d56ec0f9359735a66e6b505cd698b9ad3f735b06e6b4f5cd6c0ae2939735a5ee6b4e5cd6bdb9ad37735af2e6b5d8c946db9ad7f735afa340c04681508b838b170766341084681f18b84424f1542c6674dc40e4b75c376cb11ed551cda6b8aa816fd503fa69c76c59ed3ab3da6d6583b2cb075d960f0b2c1df63103ec6204d817a7afdc5f4b8dc96f716a12b190f8cc542781eb8e1bd68268ac3425445b9eaee58551738a22dd34278143e376509e00a04ab7537b0ea6f651d69df3ad705502deaa07f3d38f33a6dac34b8cb0eb4e2212b5a3ad38d48694a8c46ed118b4a13c081f279684effd0255a),
      (60, 0x4b92dc92683aff70b9c5a0e5212dd76238e9c9bedcd788b9afc5735f852e4b6dcd7e4b9afc7735f8148493df1702b9afd9735e3ae6bf5dcd7ea4b8d95735fbae6bf6dcd7e9b9af23735e42e6bf85cd78fb9afdf5c41c2f49a45d58b4bab16775630ef2a515d56e9baadd1755bb6e6b52dcd6a4b9ad91735a8ee6b63d7149eb9ad45735b12e6b50dcd6c3b9ad84321ea2e6b635cd6c54b9302926842a6f681c5a235212d97624f6ec49dd393ec)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0022
