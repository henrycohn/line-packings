module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case20687 : FaceCase 12 Order12.bounds tab12 where
  index := 20687
  code := ⟨"12 bcd,adef,afg,ahijb,bGkl,blc,cEh,dgi,dhKj,diKL,eIJl,ekJf",12,0x601402804010040404041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x41c63,0x4a063,0x3e273,0x46673,0x148bda85,0x5a883,0xc742a95,0x56e93,0x4ab03,0x52713,0x5eb23,0x52d33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .fan ⟨22,8,20,19⟩]
  tree := .box (.close 1 0x9041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20688 : FaceCase 12 Order12.bounds tab12 where
  index := 20688
  code := ⟨"12 bcd,adef,afg,ahijb,bGkl,blc,cEh,dgi,dhKj,diL,eIl,ekJf",12,0x601400804010040404041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x41c63,0x4a063,0x3e273,0x46673,0x148bda85,0x5a883,0xc742a95,0x56e93,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 2⟩,
    .sector ⟨16, [6, 14, 21, 18], 2⟩,
    .sector ⟨22, [8, 20, 19, 10], 2⟩,
    .sector ⟨22, [20, 19, 10, 8], 1⟩,
    .sector ⟨22, [20, 19, 10, 8], 2⟩]
  tree := .box (.close 7 0xa510a09850a3a083a041a9319140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20937 : FaceCase 12 Order12.bounds tab12 where
  index := 20937
  code := ⟨"12 bcd,adef,afg,ahijb,bkf,belc,clKh,dgKi,dhKj,diL,eGHI,fJg",12,0x205000a84010040404041000411404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x228dbc8c27,0x29023,0x1e76655237,0x25633,0x659444,0x5dda54,0x41c63,0x4a063,0x3e273,0x46673,0x1569c6886,0x2b095d696,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 20, 10], 1⟩,
    .sector ⟨10, [2, 8, 22, 4], 2⟩,
    .sector ⟨10, [8, 22, 4, 2], 1⟩,
    .sector ⟨12, [22, 21, 14, 4], 1⟩,
    .sector ⟨12, [22, 21, 14, 4], 2⟩,
    .sector ⟨16, [21, 18, 6, 14], 1⟩,
    .sector ⟨18, [16, 23, 6], 1⟩,
    .sector ⟨20, [8, 13, 15, 17], 2⟩,
    .fan ⟨16,18,6,14⟩]
  tree := .box (.close 5 0x974094baba81b4719410)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21290 : FaceCase 12 Order12.bounds tab12 where
  index := 21290
  code := ⟨"12 bcd,adef,afgh,aieb,bdHjk,bgc,cfklI,cEJ,dLG,eHlk,ejlg,gkjI",12,0x584001044008100204008410401444145,[0x228404,0x1a179b8807,0x8c03,0x1c613,0x1aca14,0x15f2b44e17,0x20c23,0xa651025,0x1d233,0x9ab5635,0x31443,0x1c93c5846,0x2da53,0x1b0321e56,0x49e83,0x52483,0x3a693,0x4ea93,0x5a8c3,0x46cc3,0x5e0d3,0x56ed3,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨8, [6, 15, 18, 20, 2], 1⟩,
    .sector ⟨12, [4, 10, 20, 22, 17], 2⟩,
    .sector ⟨12, [4, 10, 20, 22, 17], 3⟩,
    .sector ⟨12, [4, 10, 20, 22, 17], 4⟩,
    .sector ⟨12, [10, 20, 22, 17, 4], 2⟩,
    .sector ⟨12, [10, 20, 22, 17, 4], 3⟩,
    .sector ⟨16, [6, 23, 13], 1⟩,
    .sector ⟨18, [15, 22, 20, 8], 1⟩,
    .fan ⟨18,20,8,15⟩]
  tree := .box (.close 6 0xb7857583875373b2b7a28732)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21408 : FaceCase 12 Order12.bounds tab12 where
  index := 21408
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkc,cJlh,cgli,dhle,eGk,fjL,gKih",12,0x854001010002100414040400401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0x64d31bd1448,0x39843,0x5d6d0449a58,0x35e53,0x22063,0x45273,0xb566c4,0x3acc3,0x5ded3,0x952ed4,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨14, [4, 12, 22, 16], 3⟩,
    .fan ⟨6,16,8,2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,4,12,22⟩,
    .fan ⟨22,16,14,12⟩]
  tree := .box (.close 8 0x8051853185215021218082b782b68041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21409 : FaceCase 12 Order12.bounds tab12 where
  index := 21409
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkc,ckI,cIJl,dGHje,eiHL,fLg,hJK",12,0xa10000050018100a14000400401444145,[0x228404,0x341b5b38808,0x8c03,0x1c613,0x1aca14,0x2bef4644e18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x745844,0x5d5a54,0x6c1e54,0x22063,0x45273,0x4a083,0x46693,0x4e2e3,0x5a6e3,0x424f3,0x4aef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨18, [8, 16, 15, 23], 3⟩,
    .fan ⟨6,16,8,2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨18,8,16,15⟩,
    .fan ⟨18,16,15,23⟩]
  tree := .box (.close 6 0x40b8b497b487b08780438041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21410 : FaceCase 12 Order12.bounds tab12 where
  index := 21410
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkc,ckI,cIl,dGHje,eiL,fLg,hJK",12,0xa10000050010100a14000400401444145,[0x228404,0x341b5b38808,0x8c03,0x1c613,0x1aca14,0x2bef4644e18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x745844,0x5d5a54,0x6c1e54,0x22063,0x45273,0x4a083,0x46693,0xb4e2e4,0x84aef4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18], 3⟩,
    .sector ⟨14, [4, 17, 22], 1⟩,
    .sector ⟨16, [6, 13, 15, 18, 8], 1⟩,
    .sector ⟨16, [6, 13, 15, 18, 8], 2⟩,
    .sector ⟨16, [13, 15, 18, 8, 6], 1⟩,
    .sector ⟨16, [13, 15, 18, 8, 6], 2⟩,
    .sector ⟨16, [13, 15, 18, 8, 6], 3⟩,
    .sector ⟨16, [15, 18, 8, 6, 13], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨16,18,8,6⟩]
  tree := .box (.close 48 0x734242707340742042103296704296809280427021504230329642769064706476935081978096809280856042508540654063406430821090647064216350419680648061805043608180616180906461939183908354738043604380416340)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21424 : FaceCase 12 Order12.bounds tab12 where
  index := 21424
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfJh,cgl,dlKe,eKG,fLIJ,hKi",12,0x850002810002100014040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x552ef6c9028,0x1d233,0x4cd8eb55638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x956084,0x8d2694,0x64e8a4,0xac9ab4,0x56d03,0x5e913]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨20, [10, 23, 17, 19], 2⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 4 0x8610867560818041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21425 : FaceCase 12 Order12.bounds tab12 where
  index := 21425
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfJh,cgl,dlKje,eiKG,fLIJ,hKi",12,0x850002810012100014040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x552ef6c9028,0x1d233,0x4cd8eb55638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x4a083,0x46693,0x64e8a4,0xac9ab4,0x4ab03,0x56d03,0x52713,0x5e913]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨8, [2, 6, 16, 18], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨18, [16, 21, 13, 8], 2⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21427 : FaceCase 12 Order12.bounds tab12 where
  index := 21427
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfJh,cgl,dlje,eiKG,fLJ,hKi",12,0x850002010012100014040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x552ef6c9028,0x1d233,0x4cd8eb55638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x4a083,0x46693,0x64e8a4,0xac9ab4,0x956d04,0xbd2714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨18, [16, 21, 13, 8], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21428 : FaceCase 12 Order12.bounds tab12 where
  index := 21428
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfJh,cgli,dhKe,eGL,fLI,hJK",12,0xa10000810002100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x24d5d6086,0x234532696,0x75a6c4,0x95ded4,0x856ce4,0xbd22f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨14, [12, 22, 16, 4], 2⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21429 : FaceCase 12 Order12.bounds tab12 where
  index := 21429
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfJh,cgli,dhle,eKG,fLJ,hKi",12,0x850002010002100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x552ef6c9028,0x1d233,0x4cd8eb55638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x12ada085,0x11bd2695,0x64e8a4,0xac9ab4,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨14, [12, 22, 16, 4], 2⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
